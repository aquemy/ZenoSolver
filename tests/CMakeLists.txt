######################################################################################
### Exact solver (zeno_core)
######################################################################################

# Differential tests against the enumeration oracle (tests/oracle/partitionEnum.hpp).
add_executable(ut-zeno-core ut-zeno-core.cpp)
target_link_libraries(ut-zeno-core PRIVATE zeno::core zeno_build_settings)
target_include_directories(ut-zeno-core PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
add_test(NAME ut-zeno-core COMMAND ut-zeno-core)
set_tests_properties(ut-zeno-core PROPERTIES TIMEOUT 600)

# The PDDL writer against the domain file.
add_executable(ut-pddl ut-pddl.cpp)
target_link_libraries(ut-pddl PRIVATE zeno::core zeno_build_settings)
target_compile_definitions(ut-pddl PRIVATE ZS_PDDL_DIR="${PROJECT_SOURCE_DIR}/pddl")
add_test(NAME ut-pddl COMMAND ut-pddl)

# The certificate fuzz target, replayed on the seed corpus (tests/fuzz/corpus
# and the Lean test certificates). ZS_BUILD_FUZZERS builds the libFuzzer target.
add_executable(fuzz-certificate-replay fuzz/fuzz_certificate.cpp)
target_link_libraries(fuzz-certificate-replay PRIVATE zeno::core zeno_build_settings)
target_compile_definitions(fuzz-certificate-replay PRIVATE ZS_FUZZ_REPLAY)
add_test(NAME fuzz-certificate-replay
    COMMAND fuzz-certificate-replay ${CMAKE_CURRENT_SOURCE_DIR}/fuzz/corpus ${PROJECT_SOURCE_DIR}/lean/test/certificates)
if(ZS_BUILD_FUZZERS)
    add_executable(fuzz-certificate fuzz/fuzz_certificate.cpp)
    target_link_libraries(fuzz-certificate PRIVATE zeno::core zeno_build_settings)
    target_compile_options(fuzz-certificate PRIVATE -fsanitize=fuzzer)
    target_link_options(fuzz-certificate PRIVATE -fsanitize=fuzzer)
endif()

######################################################################################
### Brute-force oracle
######################################################################################

add_executable(zenoOracle oracle/main.cpp)
target_link_libraries(zenoOracle PRIVATE zeno::core zeno_build_settings)

# The oracle header shares no code with the library, and neither does its test.
add_executable(ut-oracle ut-oracle.cpp)
target_link_libraries(ut-oracle PRIVATE zeno_build_settings)
add_test(NAME ut-oracle COMMAND ut-oracle)

######################################################################################
### Golden Pareto fronts: the solver against the brute-force oracle
######################################################################################
#
# golden/instances.txt lists the instances, golden/fronts holds the fronts
# produced by the oracle. golden/known-bugs.txt lists the "<target> <instance>"
# pairs that currently fail: they are registered with WILL_FAIL so the suite
# stays green, and they start failing as soon as the bug is fixed, so the entry
# has to be removed with the fix.

set(ZS_GOLDEN_DIR ${CMAKE_CURRENT_SOURCE_DIR}/golden)
set(ZS_GOLDEN_TARGETS zeno)

# Reconfigure when the lists change.
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS
    ${ZS_GOLDEN_DIR}/instances.txt ${ZS_GOLDEN_DIR}/known-bugs.txt)

file(STRINGS ${ZS_GOLDEN_DIR}/known-bugs.txt ZS_KNOWN_BUGS REGEX "^[^#]")
file(STRINGS ${ZS_GOLDEN_DIR}/instances.txt ZS_GOLDEN_LINES REGEX "^[^#].*\\|")

foreach(line ${ZS_GOLDEN_LINES})
    string(REPLACE "|" ";" fields "${line}")
    list(GET fields 0 name)
    list(GET fields 1 args)
    string(REPLACE "@DATA@" "${ZS_GOLDEN_DIR}/data" args "${args}")
    string(STRIP "${args}" args)
    string(REGEX REPLACE " +" "|" args "${args}")
    set(expected ${ZS_GOLDEN_DIR}/fronts/${name}.front)

    # The oracle must reproduce the committed fronts.
    add_test(NAME golden/zenoOracle/${name}
        COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zenoOracle> -DARGS=${args}
                -DEXPECTED=${expected} -P ${ZS_GOLDEN_DIR}/checkFront.cmake)
    set_tests_properties(golden/zenoOracle/${name} PROPERTIES LABELS "golden;oracle" TIMEOUT 300)

    foreach(target ${ZS_GOLDEN_TARGETS})
        set(test golden/${target}/${name})
        add_test(NAME ${test}
            COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:${target}> -DARGS=${args}
                    -DEXPECTED=${expected} -P ${ZS_GOLDEN_DIR}/checkFront.cmake)
        set_tests_properties(${test} PROPERTIES LABELS "golden" TIMEOUT 300)
        list(FIND ZS_KNOWN_BUGS "${target} ${name}" known)
        if(NOT known EQUAL -1)
            set_tests_properties(${test} PROPERTIES WILL_FAIL TRUE LABELS "golden;known-bug")
        endif()
    endforeach()

    # The same front with every algorithmic optimisation off (zeno/switches.hpp):
    # the ablation benchmarks compare against this path, so it must stay exact too.
    add_test(NAME golden/zeno-switches-off/${name}
        COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=${args}|--switches|all=off"
                -DEXPECTED=${expected} -P ${ZS_GOLDEN_DIR}/checkFront.cmake)
    set_tests_properties(golden/zeno-switches-off/${name} PROPERTIES LABELS "golden;switches" TIMEOUT 300)

    # Its certificate must be accepted by the reference checker.
    add_test(NAME golden/certificate/${name}
        COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> -DARGS=${args}
                -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/${name}.cert
                -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
    set_tests_properties(golden/certificate/${name} PROPERTIES LABELS "golden;certificate" TIMEOUT 300)
endforeach()

# A metric instance (--metric) end to end: its table satisfies (AΔ) but not
# (A1), and a gap needs the forest bound, which `zeno check` accepts relying on
# A1|AD (Theorem 4.4). It is too large for the golden oracle.
add_test(NAME metric/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|5|-t|7|-p|4|--metric|plane|--seed|5|-r|0.3|--random-costs|0,60"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/metric-plane-s5.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(metric/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming S A1\\|AD")

######################################################################################
### The planner scorer (bench/tools/score_front.py)
######################################################################################

# Python unit tests on the homepage example, and zeno's own front scored against
# the problem `zeno pddl` writes. Skipped without a Python 3 interpreter.
find_package(Python3 COMPONENTS Interpreter)
if(Python3_Interpreter_FOUND)
    add_test(NAME score-front
             COMMAND Python3::Interpreter -m unittest discover -s ${CMAKE_CURRENT_SOURCE_DIR}/score -v)
    set_tests_properties(score-front PROPERTIES ENVIRONMENT "ZENO=$<TARGET_FILE:zeno>")
endif()
