######################################################################################
### Exact solver (zeno_core)
######################################################################################

# Differential tests against the enumeration oracle (tests/oracle/partitionEnum.hpp).
add_executable(ut-zeno-core ut-zeno-core.cpp)
target_link_libraries(ut-zeno-core PRIVATE zeno::core zeno_build_settings)
target_include_directories(ut-zeno-core PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
add_test(NAME ut-zeno-core COMMAND ut-zeno-core)
set_tests_properties(ut-zeno-core PROPERTIES TIMEOUT 600)

# The aligned route (Theorem 5.12): aligned durations, the hub triangles (T),
# and certificates that list T+AL.
add_executable(ut-aligned ut-aligned.cpp)
target_link_libraries(ut-aligned PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-aligned COMMAND ut-aligned)
set_tests_properties(ut-aligned PROPERTIES TIMEOUT 600)

# The work bound (Proposition 3.7): W from the shortest route, its use on the
# fastest point, and certificates with `fastest work` and the token T.
add_executable(ut-work ut-work.cpp)
target_link_libraries(ut-work PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-work COMMAND ut-work)
set_tests_properties(ut-work PROPERTIES TIMEOUT 600)

# The price bound (Proposition 3.8): the dynamic programs and the verification
# of the checkers, the price search, its use in the bracket, and certificates
# with the kind `price`.
add_executable(ut-price ut-price.cpp)
target_link_libraries(ut-price PRIVATE zeno::core zeno_build_settings)
target_compile_definitions(ut-price PRIVATE ZS_LEAN_CERTIFICATES="${PROJECT_SOURCE_DIR}/lean/test/certificates")
add_test(NAME ut-price COMMAND ut-price)
set_tests_properties(ut-price PROPERTIES TIMEOUT 1500)

# Instances on a flight graph and their certificates, format v3 (Theorem 8.17): the readers,
# the simulation on a graph, the bounds of the trees, and the verdicts on the Lean test
# certificates of the format (lean/test/certificates/*/v3-*.cert), which lean/test/run.sh
# checks with the Lean checker.
add_executable(ut-graph ut-graph.cpp)
target_link_libraries(ut-graph PRIVATE zeno::core zeno_build_settings)
target_compile_definitions(ut-graph PRIVATE ZS_LEAN_CERTIFICATES="${PROJECT_SOURCE_DIR}/lean/test/certificates")
add_test(NAME ut-graph COMMAND ut-graph)
set_tests_properties(ut-graph PROPERTIES TIMEOUT 600)

# zeno graph at the command line: the front of the instance of Example 8.18 with a flight between
# the hubs, its certificate written and accepted by zeno check.
add_test(NAME graph/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> -DGRAPH=${CMAKE_CURRENT_SOURCE_DIR}/graph/hubflight.graph
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/graph-hubflight.cert -P ${CMAKE_CURRENT_SOURCE_DIR}/graph/checkGraph.cmake)
set_tests_properties(graph/certificate PROPERTIES LABELS "certificate" TIMEOUT 300)

# The front without hand-over (Theorems 5.17 and 6.11): against an enumeration
# of the odd partitions, with checked plans that fly crossings only.
add_executable(ut-no-handover ut-no-handover.cpp)
target_link_libraries(ut-no-handover PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-no-handover COMMAND ut-no-handover)
set_tests_properties(ut-no-handover PROPERTIES TIMEOUT 600)

# The one-plane route (Corollary 5.18): solveBracket's exact front of one plane
# under (H) against an enumeration, its certificates with the kind `odd` and the
# token H, and their mutants.
add_executable(ut-one-plane ut-one-plane.cpp)
target_link_libraries(ut-one-plane PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-one-plane COMMAND ut-one-plane)
set_tests_properties(ut-one-plane PROPERTIES TIMEOUT 600)

# The run configurations (t = p + 1; doc/theory/guarantees.md, Definition 7.5): the simulator
# with flights between central cities, runConfigurations against an enumeration, solveBracket
# against fronts of the flow model (run-configs/flow-fronts.list, written by
# run-configs/make_fixtures.py), and no certificate with a plan that flies between central cities.
add_executable(ut-run-configs ut-run-configs.cpp)
target_link_libraries(ut-run-configs PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-run-configs COMMAND ut-run-configs ${CMAKE_CURRENT_SOURCE_DIR}/run-configs/flow-fronts.list)
set_tests_properties(ut-run-configs PROPERTIES TIMEOUT 600)

# The thread configurations (t = p + r; doc/theory/exact-front.md, Definition 5.23):
# threadConfigurations against an enumeration and against runConfigurations (r = 1), solveBracket
# against fronts of the flow model for t = p + 2 and t = p + 3 (thread-configs/flow-fronts.list,
# written by thread-configs/make_fixtures.py), and the certificates of fronts whose plans are
# thread configurations, with their mutants.
add_executable(ut-thread-configs ut-thread-configs.cpp)
target_link_libraries(ut-thread-configs PRIVATE zeno::core zeno_build_settings)
add_test(NAME ut-thread-configs COMMAND ut-thread-configs ${CMAKE_CURRENT_SOURCE_DIR}/thread-configs/flow-fronts.list)
set_tests_properties(ut-thread-configs PROPERTIES TIMEOUT 900)

# The statistics of zeno --stats-json: L per gap against the enumeration oracle,
# and the bounds recorded per gap of non-symmetric brackets.
add_executable(ut-stats ut-stats.cpp)
target_link_libraries(ut-stats PRIVATE zeno::core zeno_build_settings)
target_include_directories(ut-stats PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
add_test(NAME ut-stats COMMAND ut-stats)
set_tests_properties(ut-stats PROPERTIES TIMEOUT 600)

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
### The aligned route (Theorem 5.12), at the command line
######################################################################################
#
# aligned/aligned.dat: d = (1, 3), dbar = (2, 5), aligned, with a central flight of 3 that
# satisfies the hub triangles (T) and violates (A1-NS). aligned/example-5-10.dat: Example 5.10
# of the theory note, whose two cities are crossed. aligned/short-flight.dat: the aligned
# durations with a central flight of 2, which violates (T).

set(ZS_ALIGNED_DIR ${CMAKE_CURRENT_SOURCE_DIR}/aligned)

# The solver names the route, reports the front as exact, and the certificate lists T+AL.
add_test(NAME aligned/report
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/aligned.dat|--stats" -DCODE=0
            "-DEXPECT=hub durations are aligned@central flights violate (A1-NS) but satisfy the hub triangles (T), and the durations are aligned@4 of 4 gaps certified; the front is exact, assuming T+AL@flights: A1-NS no, T yes, aligned yes, crossed pairs 0, route T+AL"
            "-DREJECT=warning@unproved"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME aligned/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/aligned.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/aligned.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(aligned/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T\\+AL")

# Crossed durations (Example 5.10, t = p + 1): the pair is named. The run configurations give the
# plan of makespan 8 that flies the central flight; the work bound and prices certify the two
# points, so the front is exact, assuming T. Its certificate lists the central flight 1 2.
add_test(NAME aligned/crossed
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/example-5-10.dat|--stats" -DCODE=0
            "-DEXPECT=hub durations are not aligned: 1 crossed pair of cities, for example c1 and c2 (d 1 < 3, dbar 3 > 1)@warning: central flights violate (A1-NS)@Theorem 5.12 does not apply either: the durations are not aligned@non-symmetric instance: 2 achieved points; fastest makespan certified; 1 of 1 gaps certified; the front is exact, assuming T@the fastest plan found takes 8, so W certifies it@1 of the 2 achieved points is the plan of a run configuration, 1 with flights between central cities; each is checked by simulation and certifies nothing@gap between makespans 8 and 10 certified by the price bound (Proposition 3.8): a plan with makespan < 10 costs at least 15"
            "-DREJECT=the front is a bracket@violates the hub triangles@no certificate"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME aligned/crossed-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/example-5-10.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/example-5-10.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(aligned/crossed-certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[\r\n]+central: the plans fly 1 listed central flight")

# The same with the switch run-configs off: the points of the plans without central flight, nothing
# but lemma R and the work bound counts at the fast end, and the front is a bracket.
add_test(NAME aligned/crossed-no-run-configs
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/example-5-10.dat|--stats|--switches|run-configs=off|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/example-5-10-off.cert" -DCODE=1
            "-DEXPECT=hub durations are not aligned: 1 crossed pair of cities, for example c1 and c2 (d 1 < 3, dbar 3 > 1)@warning: central flights violate (A1-NS)@Theorem 5.12 does not apply either: the durations are not aligned@fastest makespan not certified (no plan is faster than 8, and the bound that reaches 10 needs@the front is a bracket@no certificate: @and the durations are not aligned@work bound (Proposition 3.7): no plan is faster than W = ceil((2t - p) Phi / p) = 8, where Phi = 4 is the shortest route from C_I to C_G"
            "-DREJECT=the front is exact@violates the hub triangles@run configurations (t = p + 1"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# The --stats line of the run configurations (Example 5.10, no certificate asked).
add_test(NAME aligned/crossed-stats
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/example-5-10.dat|--stats" -DCODE=0
            "-DEXPECT=the front is exact, assuming T@run configurations: applied yes, timetables 24, complete yes, routes through at most 2 cities, points 1, with central flights 1, rejected 0"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# t = p + 2 (Example 4.4 of doc/theory/guarantees.md: five cities, t = 4, p = 2, within the triangle
# inequality): the point (15, 22) of the front of all plans is a thread configuration that flies
# between central cities; the work bound and prices certify the seven points, and the certificate
# lists the central flight.
set(ZS_THREAD_DIR ${CMAKE_CURRENT_SOURCE_DIR}/thread-configs)
add_test(NAME thread/example-4-4
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|5|-t|4|-p|2|-d|${ZS_THREAD_DIR}/example-4-4.dat|--stats" -DCODE=0
            "-DEXPECT=non-symmetric instance: 7 achieved points; fastest makespan certified; 6 of 6 gaps certified; the front is exact, assuming T@thread configurations (t >= p + 2; doc/theory/exact-front.md, Definition 5.23): 1 of the 7 achieved points is the plan of a thread configuration, 1 with flights between central cities; each is checked by simulation and certifies nothing@gap between makespans 22 and 24 certified by the price bound (Proposition 3.8): a plan with makespan < 24 costs at least 15@thread configurations: applied yes, searched yes, fastest point searched no, gaps searched 1, sets of routes @, complete yes, sets of routes through at most 10 cities, sets left unfinished 0, stopped at the work limit no, points 1, rejected 0, seconds"
            "-DREJECT=the front is a bracket@no certificate@run configurations (t = p + 1"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME thread/example-4-4-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|5|-t|4|-p|2|-d|${ZS_THREAD_DIR}/example-4-4.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/example-4-4.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(thread/example-4-4-certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[\r\n]+central: the plans fly 1 listed central flight")
# The same with the switch thread-configs off: the points of the plans without central flight; the
# gap between 20 and 24 stays open, and the front is a bracket.
add_test(NAME thread/example-4-4-no-thread-configs
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|5|-t|4|-p|2|-d|${ZS_THREAD_DIR}/example-4-4.dat|--stats|--switches|thread-configs=off|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/example-4-4-off.cert" -DCODE=1
            "-DEXPECT=non-symmetric instance: 6 achieved points; fastest makespan certified; 4 of 5 gaps certified; the front is a bracket@unproved gap between makespans 20 and 24@no certificate: "
            "-DREJECT=the front is exact@thread configurations (t >= p + 2"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
# A front that the bounds certify is not searched (Example 5.10 with one passenger more).
add_test(NAME thread/not-searched
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|4|-p|2|-d|${ZS_ALIGNED_DIR}/example-5-10.dat|--stats" -DCODE=0
            "-DEXPECT=the front is exact@thread configurations (t >= p + 2; doc/theory/exact-front.md, Definition 5.23): not searched, the fastest point and every gap are certified@thread configurations: applied yes, searched no, fastest point searched no, gaps searched 0, sets of routes 0, timetables 0, work 0, complete yes"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# Aligned durations, but a central flight shorter than (T) allows: the flight is named.
add_test(NAME aligned/short-flight
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/short-flight.dat|--stats" -DCODE=0
            "-DEXPECT=hub durations are aligned@Theorem 5.12 does not apply either: the central flight between c1 and c2 (2) violates the hub triangles (T)@0 of 4 gaps certified; the front is a bracket@unproved gap between makespans 7 and 9: closed by the roles bound, which needs (A1-NS), or (T) and aligned durations@flights: A1-NS no, T no, aligned yes, crossed pairs 0, route none"
            "-DREJECT=the front is exact@durations are not aligned"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

######################################################################################
### The price bound on the instance's central flights (Theorem 8.13), at the command line
######################################################################################
#
# lean/test/instances/v2pc-fast.dat: d = (6, 8), dbar = (8, 1), c = (7, 9), a central flight of 8
# (the least duration that (T) allows is 7), t = 3, p = 2. No prices rule out makespan 23 on the
# least table; on the instance's flight they do. v2pc-n4.dat: four cities, one point, two central
# flights listed for the bound alone.

set(ZS_LEAN_INSTANCES ${CMAKE_SOURCE_DIR}/lean/test/instances)

# The solver names the flight, says for which tables the front is exact, and counts the stage.
add_test(NAME price-central/report
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2pc-fast.dat|--threads|1|--stats" -DCODE=0
            "-DEXPECT=non-symmetric instance: 4 achieved points; fastest makespan certified; 3 of 3 gaps certified; the front is exact, assuming T@price bound on the instance's central flights (Theorem 8.13): 1 bound is verified on 1 listed central flight (c1-c2 8) and on the least durations that (T) allows for the others; the front is exact for the central tables that agree with the listed flights and satisfy (T), and a certificate lists them@price bound (Proposition 3.8): no plan has makespan at most 23, so the fastest plan found (24) is the fastest; prices on 3 flights, denominator 1, verified on the listed central flights@gap between makespans 24 and 25 certified by the price bound (Proposition 3.8): a plan with makespan < 25 costs at least 41 (achieved: 41; prices on 5 flights, denominator 1, verified on the least central table that the hub triangles (T) allow)@price central: searched yes, gaps tried 0, certified 0, fastest tried yes, certified yes, pivots 6, evaluations 1, evaluations to choose the flights 2, pairs of cities 1, listed for the bounds 0, seconds "
            "-DREJECT=the front is a bracket@not certified"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price-central/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2pc-fast.dat|--threads|1"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/price-central-fast.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price-central/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[\r\n]+central: the certificate lists 1 central flight; a plan flies between central cities only along a listed flight, with the listed duration \\(checked\\), 1 price bound \\(Proposition 3.8\\) is verified on the listed flights")

# The kind `split` (Theorem 8.15). lean/test/instances/v2split.dat: d = (3, 8), dbar = (7, 4), c = (8, 3), a
# central flight of 10, t = 3, p = 2 (E18's class c: the price bound stops at 26 below makespan 26 and every plan
# costs 27). v2split.splits holds a tree found by experiments/E22_split: at most 2 landings in city 1, or at least 3.
add_test(NAME split/report
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2split.dat|--splits|${ZS_LEAN_INSTANCES}/v2split.splits|--threads|1" -DCODE=0
            "-DEXPECT=non-symmetric instance: 3 achieved points; fastest makespan certified; 2 of 2 gaps certified; the front is exact, assuming T@case splits (--splits): 1 tree read, 1 gap certified by one (verified on the least central table that the hub triangles (T) allow)@gap between makespans 24 and 26 certified by case splits on the landings of the cities (Theorem 8.15): a plan with makespan < 26 costs at least 27 (achieved: 27; 2 cases, each closed by a price bound with charges on the landings (Proposition 8.14), verified on the least central table that the hub triangles (T) allow; the tree was read from --splits)"
            "-DREJECT=the front is a bracket@unproved gap"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME split/without
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2split.dat|--threads|1" -DCODE=0
            "-DEXPECT=non-symmetric instance: 3 achieved points; fastest makespan certified; 1 of 2 gaps certified; the front is a bracket@unproved gap between makespans 24 and 26"
            "-DREJECT=case splits"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME split/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2split.dat|--splits|${ZS_LEAN_INSTANCES}/v2split.splits|--threads|1"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/split.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(split/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[\r\n]+split: 1 gap is closed by case splits on the numbers of landings in the cities, 2 cases in all")

# Two flights listed for the bound alone, of six pairs of cities; no plan flies between cities.
add_test(NAME price-central/listed
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|4|-t|4|-p|3|-d|${ZS_LEAN_INSTANCES}/v2pc-n4.dat|--threads|1|--stats" -DCODE=0
            "-DEXPECT=the front is exact, assuming T@1 bound is verified on 2 listed central flights (c1-c2 7, c1-c4 6) and on the least durations that (T) allows for the others@pairs of cities 6, listed for the bounds 2, seconds "
            "-DREJECT=the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price-central/listed-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|4|-t|4|-p|3|-d|${ZS_LEAN_INSTANCES}/v2pc-n4.dat|--threads|1"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/price-central-n4.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price-central/listed-certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "central: the certificate lists 2 central flights")

# price-central/least-table.dat (E15's cell ns-crossed, n = 12, p = 2, t = 6, draw 82). On the machine of E20's
# first run the program of the least table stopped at its work limit on one gap, and the prices that the program
# of the instance's table found verified on the least table as well: zeno wrote a `price-central` bound with no
# listed flight, which both checkers reject. Such a bound is now stated as `price`. Which program finds the
# prices depends on the floating-point arithmetic of the platform, so the test asks only what must hold
# everywhere: the front is exact and its certificate is accepted.
set(ZS_PRICE_CENTRAL_DIR ${CMAKE_CURRENT_SOURCE_DIR}/price-central)
add_test(NAME price-central/least-table
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|12|-t|6|-p|2|-d|${ZS_PRICE_CENTRAL_DIR}/least-table.dat|--threads|1|--stats" -DCODE=0
            "-DEXPECT=15 of 15 gaps certified; the front is exact, assuming T"
            "-DREJECT=the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price-central/least-table-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|12|-t|6|-p|2|-d|${ZS_PRICE_CENTRAL_DIR}/least-table.dat|--threads|1"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/price-central-least-table.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price-central/least-table-certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T")

# The certificate guard of the command line (fixed in d4ae314). price-central/open-gaps.dat (E15's cell
# asymmetric-between-hubs, n = 6, p = 4, t = 12, draw 75): the bracket leaves one gap open (`open 1` in the
# gap proofs) and prices certify it, so the front is exact and its certificate must be written and accepted.
# The refinement takes about 3 s (far longer under the sanitizers), so the wall-clock limit is lifted.
add_test(NAME price/open-gaps-report
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|6|-t|12|-p|4|-d|${ZS_PRICE_CENTRAL_DIR}/open-gaps.dat|--threads|1|--refine-seconds|3600|--stats|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/open-gaps-report.cert" -DCODE=0
            "-DEXPECT=28 of 28 gaps certified; the front is exact, assuming T@gap proofs: balanced 11 roles 17"
            "-DREJECT=no certificate@the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
# Without the fast path of the balanced program (switch role-dp), one gap stays open and the prices certify it.
add_test(NAME price/open-gaps-report-role-dp-off
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|6|-t|12|-p|4|-d|${ZS_PRICE_CENTRAL_DIR}/open-gaps.dat|--threads|1|--refine-seconds|3600|--stats|--switches|role-dp=off|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/open-gaps-role-dp-off.cert"
            "-DEXPECT=28 of 28 gaps certified; the front is exact, assuming T@gap proofs: balanced 4 lagrangian 6 open 1 roles 17"
            "-DREJECT=no certificate@the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
# The switch balanced-first off: the Lagrangian bound first, the same verdict with other proof kinds.
add_test(NAME price/open-gaps-report-lagrangian-first
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|6|-t|12|-p|4|-d|${ZS_PRICE_CENTRAL_DIR}/open-gaps.dat|--threads|1|--refine-seconds|3600|--stats|--switches|balanced-first=off"
            "-DEXPECT=28 of 28 gaps certified; the front is exact, assuming T@gap proofs: balanced 3 lagrangian 8 roles 17"
            "-DREJECT=the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price/open-gaps-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|6|-t|12|-p|4|-d|${ZS_PRICE_CENTRAL_DIR}/open-gaps.dat|--threads|1|--refine-seconds|3600"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/open-gaps.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price/open-gaps-report price/open-gaps-report-lagrangian-first price/open-gaps-report-role-dp-off price/open-gaps-certificate PROPERTIES TIMEOUT 1500)
set_tests_properties(price/open-gaps-certificate PROPERTIES LABELS "certificate"
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T")

# With the switch off the fastest point has no bound, the front is a bracket and no certificate is written.
add_test(NAME price-central/off
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_LEAN_INSTANCES}/v2pc-fast.dat|--threads|1|--stats|--switches|price-central=off|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/price-central-off.cert" -DCODE=1
            "-DEXPECT=fastest makespan not certified@3 of 3 gaps certified; the front is a bracket@no certificate: the front is a bracket, its fastest makespan is not certified"
            "-DREJECT=the front is exact@Theorem 8.13"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

######################################################################################
### One plane (Corollary 5.18), at the command line
######################################################################################
#
# aligned/one-plane-crossed.dat: d = (1, 4, 5), dbar = (9, 4, 5), c = (7, 3, 1), a table within the
# triangle inequality that violates (A1-NS); city 1 is crossed with the other two. With one plane
# and t = 3 the front is that of the odd multisets of 5 landings: six points, exact, assuming H.
# aligned/one-plane-short.dat: Example 5.10's durations with a central flight of 1, which violates
# the hub triangles through C_I (|d_1 - d_2| = 2): the bracket runs and nothing is certified by odd.

# The solver names the corollary, reports the front as exact assuming H, and every gap is odd.
add_test(NAME one-plane/report
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|1|-d|${ZS_ALIGNED_DIR}/one-plane-crossed.dat|--stats" -DCODE=0
            "-DEXPECT=hub durations are not aligned: 2 crossed pairs of cities@one plane, and the central flights satisfy the hub triangles through C_I (H): the front of all plans is the front of the odd multisets of 2t - 1 landings, a landing at x weighing d_x + dbar_x, whatever the durations to C_G (Corollary 5.18)@non-symmetric instance: 6 achieved points; fastest makespan certified; 5 of 5 gaps certified; the front is exact, assuming H@gap proofs: odd 5@flights: A1-NS no, T yes, aligned no, crossed pairs 2, route none"
            "-DREJECT=warning@unproved@the front is a bracket@price bound (Proposition 3.8):"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME one-plane/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|1|-d|${ZS_ALIGNED_DIR}/one-plane-crossed.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/one-plane-crossed.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(one-plane/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming H[\r\n]+H: one plane \\(checked\\)")

# The default table satisfies (H): the same route, without a central-flight table.
add_test(NAME one-plane/default-table
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|2|-t|3|-p|1|-d|${CMAKE_SOURCE_DIR}/lean/test/instances/v2r26.dat" -DCODE=0
            "-DEXPECT=one plane, and the central flights satisfy the hub triangles through C_I (H)@the front is exact, assuming H"
            "-DREJECT=warning@the front is a bracket"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# With the switch off the bracket runs: the same six points, certified here by lemma R and prices under T.
add_test(NAME one-plane/switch-off
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|1|-d|${ZS_ALIGNED_DIR}/one-plane-crossed.dat|--switches|one-plane=off|--stats" -DCODE=0
            "-DEXPECT=warning: central flights violate (A1-NS)@non-symmetric instance: 6 achieved points@the front is exact, assuming T@gap proofs: relaxed 3 roles 2"
            "-DREJECT=one plane, and@assuming H@odd"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# A central flight shorter than (H) allows: no odd bound, the front is a bracket, no certificate.
add_test(NAME one-plane/short-flight
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|1|-d|${ZS_ALIGNED_DIR}/one-plane-short.dat|--stats|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/one-plane-short.cert" -DCODE=1
            "-DEXPECT=warning: central flights violate (A1-NS)@the central flight between c1 and c2 (1) violates the hub triangles (T)@fastest makespan not certified (no plan is faster than 15@the front is a bracket@no certificate: "
            "-DREJECT=one plane, and@assuming H@the front is exact"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

######################################################################################
### The work bound (Proposition 3.7), at the command line
######################################################################################
#
# aligned/work-crossed.dat: d = (1, 4, 5), dbar = (9, 4, 5), t = 3, p = 2, a table within the
# triangle inequality, hence (T), that violates (A1-NS); city 1 is crossed with the other two. Only
# lemma R (4) and the work bound (W = 16) count, and W is the makespan of the fastest plan.
# aligned/work-shortcut.dat: a central flight of 1 between d = (1, 9), dbar = (9, 1): the shortest
# route from C_I to C_G (3) goes through it, and W = 6 is below every plan zeno finds.

add_test(NAME work/crossed
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/work-crossed.dat|--stats" -DCODE=0
            "-DEXPECT=hub durations are not aligned: 2 crossed pairs@fastest makespan certified; 2 of 2 gaps certified; the front is exact@W = ceil((2t - p) Phi / p) = 16, where Phi = 8 is the shortest route from C_I to C_G@so W certifies it@work bound: Phi 8, W 16, one-city Phi 8, one-city W 16, lemma R 4, bracket 4, lower 16, fastest achieved 16, certifies yes, needed yes"
            "-DREJECT=assuming@unproved"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME work/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/work-crossed.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/work-crossed.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(work/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[^+]")
# aligned/work-no-t.dat: t = 6, p = 3, a central flight of 3 between d = (6, 1), dbar = (1, 3) that
# violates (T). The work bound of this table (12) is the makespan of the only point, so the bounds
# close; a certificate holds no table and could state the bound under (T) only, so none can be
# written, and the front is not reported as exact.
add_test(NAME work/no-certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|3|-t|6|-p|3|-d|${ZS_ALIGNED_DIR}/work-no-t.dat|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/work-no-t.cert" -DCODE=1
            "-DEXPECT=fastest makespan certified; 0 of 0 gaps certified; the bounds close the front for these central flights, but no certificate can state it, so it is not reported as exact@  no certificate: the fastest point is certified by the work bound (Proposition 3.7) for the central flights of this instance@zeno: no certificate: "
            "-DREJECT=the front is exact"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# t = p + 1: the run configurations fly the central flight of 1 and bring the fastest plan found
# from 28 to 19; W = 6 stays below it, so the front is a bracket.
add_test(NAME work/shortcut
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/work-shortcut.dat|--stats|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/work-shortcut.cert" -DCODE=1
            "-DEXPECT=fastest makespan not certified (no plan is faster than 6)@W = ceil((2t - p) Phi / p) = 6, where Phi = 3 is the shortest route from C_I to C_G in the central flight table (through central flights; min_i (d_i + dbar_i) = 10)@the fastest plan found takes 19@with flights between central cities@no certificate: the front is a bracket"
            "-DREJECT=the front is exact"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME work/shortcut-no-run-configs
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|2|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/work-shortcut.dat|--stats|--switches|run-configs=off|--certificate|${CMAKE_CURRENT_BINARY_DIR}/certificates/work-shortcut-off.cert" -DCODE=1
            "-DEXPECT=fastest makespan not certified (no plan is faster than 6, and the bound that reaches 28 needs@W = ceil((2t - p) Phi / p) = 6, where Phi = 3 is the shortest route from C_I to C_G in the central flight table (through central flights; min_i (d_i + dbar_i) = 10)@no certificate: "
            "-DREJECT=the front is exact@run configurations (t = p + 1"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

######################################################################################
### The price bound (Proposition 3.8), at the command line
######################################################################################
#
# aligned/price-crossed.dat: d = (2, 1, 4), dbar = (8, 6, 6), c = (1, 6, 6), t = 3, p = 2, central
# flights 2, 2, 3 that satisfy (T) and violate (A1-NS); cities 1 and 3 are crossed. Lemma R (4) and
# the work bound (14) leave the fastest point (19) and the three gaps open; prices on the least table
# that (T) allows certify all four, so the front is exact, and the certificate lists T. With the
# switch price-bound off, the same instance is a bracket.

add_test(NAME price/crossed
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/price-crossed.dat|--stats" -DCODE=0
            "-DEXPECT=so only lemma R, the work bound (Proposition 3.7) and the price bound (Proposition 3.8) count below@fastest makespan certified; 3 of 3 gaps certified; the front is exact, assuming T@price bound (Proposition 3.8): no plan has makespan at most 18, so the fastest plan found (19) is the fastest@gap between makespans 19 and 22 certified by the price bound (Proposition 3.8): a plan with makespan < 22 costs at least 19 (achieved: 19@price bound: searched yes, gaps tried 3, certified 3, beyond the size caps 0, fastest tried yes, certified yes"
            "-DREJECT=unproved@open gap"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/price-crossed.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/price-crossed.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[^+]")
add_test(NAME price/off
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|3|-t|3|-p|2|-d|${ZS_ALIGNED_DIR}/price-crossed.dat|--stats|--switches|price-bound=off" -DCODE=0
            "-DEXPECT=0 of 3 gaps certified; the front is a bracket@price bound: searched no, gaps tried 0"
            "-DREJECT=the front is exact@certified by the price bound"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

# aligned/price-program.dat: d = (11, 20, 12), dbar = (19, 15, 19), c = (2, 1, 25), t = 6, p = 3, a
# central table within (T) that violates (A1-NS) (E18's draw 55 of the map family for n = 3). The
# work bound certifies the fastest point (90) and prices the four gaps. The supergradient ascent
# finds three of them; the gap between 98 and 100 needs the linear program of the prices (switch
# price-program), which certifies all four, so the front is exact and both checkers accept its
# certificate. With the switch off the search is the ascent alone and the front is a bracket.
add_test(NAME price-program/on
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|6|-p|3|-d|${ZS_ALIGNED_DIR}/price-program.dat|--stats" -DCODE=0
            "-DEXPECT=fastest makespan certified; 4 of 4 gaps certified; the front is exact, assuming T@gap between makespans 98 and 100 certified by the price bound (Proposition 3.8): a plan with makespan < 100 costs at least 14 (achieved: 14@price bound: searched yes, gaps tried 4, certified 4, beyond the size caps 0, fastest tried no, certified no, beyond the size caps no, out of time 0, iterations 0, evaluations @price program: searches 4, certified 4, finished without prices 0, no verdict 0, pivots "
            "-DREJECT=unproved@open gap"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)
add_test(NAME price-program/certificate
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno> "-DARGS=-n|3|-t|6|-p|3|-d|${ZS_ALIGNED_DIR}/price-program.dat"
            -DCERT=${CMAKE_CURRENT_BINARY_DIR}/certificates/price-program.cert
            -P ${ZS_GOLDEN_DIR}/checkCertificate.cmake)
set_tests_properties(price-program/certificate PROPERTIES LABELS "certificate" TIMEOUT 300
    PASS_REGULAR_EXPRESSION "certificate accepted, assuming T[^+]")
add_test(NAME price-program/off
    COMMAND ${CMAKE_COMMAND} -DEXE=$<TARGET_FILE:zeno>
            "-DARGS=-n|3|-t|6|-p|3|-d|${ZS_ALIGNED_DIR}/price-program.dat|--stats|--switches|price-program=off" -DCODE=0
            "-DEXPECT=3 of 4 gaps certified; the front is a bracket@unproved gap between makespans 98 and 100@price bound: searched yes, gaps tried 4, certified 3@price program: searches 0, certified 0, finished without prices 0, no verdict 0, pivots 0"
            "-DREJECT=the front is exact"
            -P ${ZS_ALIGNED_DIR}/checkReport.cmake)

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

    # The plan re-timer (bench/tools/retime_plan.py): plans with collapsed or inverted starts, checked by
    # an executor of the domain written apart from the tool.
    add_test(NAME retime-plan
             COMMAND Python3::Interpreter -m unittest discover -s ${CMAKE_CURRENT_SOURCE_DIR}/retime -v)

    # The front and instance descriptors (bench/tools/describe_front.py): hand-made fronts, a
    # brute-force check of the supported points, and the tool on zeno's own fronts. Python 3.11+.
    if(Python3_VERSION VERSION_GREATER_EQUAL 3.11)
        add_test(NAME describe-front
                 COMMAND Python3::Interpreter -m unittest discover -s ${CMAKE_CURRENT_SOURCE_DIR}/describe -v)
        set_tests_properties(describe-front PROPERTIES ENVIRONMENT "ZENO=$<TARGET_FILE:zeno>")

        # The seeded instance pool (bench/tools/pool.py): the example spec drawn twice gives the same
        # files, every regime is confirmed by zeno, E12's construction is unchanged.
        add_test(NAME instance-pool
                 COMMAND Python3::Interpreter -m unittest discover -s ${CMAKE_CURRENT_SOURCE_DIR}/pool -v)
        set_tests_properties(instance-pool PROPERTIES ENVIRONMENT "ZENO=$<TARGET_FILE:zeno>" TIMEOUT 600)
    endif()

    # zeno --stats-json end to end: the per-gap records against the certificates and the
    # stderr report, and the default output unchanged by the option (doc/stats-json.md).
    add_test(NAME stats-json
             COMMAND Python3::Interpreter -m unittest discover -s ${CMAKE_CURRENT_SOURCE_DIR}/stats -v)
    set_tests_properties(stats-json PROPERTIES ENVIRONMENT "ZENO=$<TARGET_FILE:zeno>" TIMEOUT 600)
endif()
