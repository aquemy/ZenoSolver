# Run 'EXE graph GRAPH --certificate CERT', which must print the front "0 9", "2 8", "4 5", "8 4"
# and say that it is exact, then 'EXE check CERT', which must accept the certificate.
# Usage: cmake -DEXE=... -DGRAPH=... -DCERT=... -P checkGraph.cmake
get_filename_component(dir "${CERT}" DIRECTORY)
file(MAKE_DIRECTORY "${dir}")
execute_process(
    COMMAND "${EXE}" graph "${GRAPH}" --certificate "${CERT}"
    OUTPUT_VARIABLE front
    ERROR_VARIABLE errors
    RESULT_VARIABLE status)
if(NOT status EQUAL 0)
    message(FATAL_ERROR "${EXE} graph exited with '${status}'\n${errors}")
endif()
if(NOT front STREQUAL "0 9\n2 8\n4 5\n8 4\n")
    message(FATAL_ERROR "unexpected front:\n${front}")
endif()
if(NOT errors MATCHES "the front is exact")
    message(FATAL_ERROR "the front is not reported exact:\n${errors}")
endif()
execute_process(
    COMMAND "${EXE}" check "${CERT}"
    OUTPUT_VARIABLE report
    RESULT_VARIABLE status)
if(NOT status EQUAL 0 OR NOT report MATCHES "certificate accepted, assuming nothing")
    message(FATAL_ERROR "certificate rejected:\n${report}")
endif()
message(STATUS "${report}")
