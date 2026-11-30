# Run EXE with ARGS (words separated by '|'). Its standard error must contain every string of
# EXPECT and none of REJECT (strings separated by '@'); with CODE, it must exit with that code.
# Usage: cmake -DEXE=... -DARGS=... -DEXPECT=... [-DREJECT=...] [-DCODE=...] -P checkReport.cmake
string(REPLACE "|" ";" arguments "${ARGS}")
execute_process(
    COMMAND "${EXE}" ${arguments}
    OUTPUT_QUIET
    ERROR_VARIABLE report
    RESULT_VARIABLE status)
if(DEFINED CODE AND NOT status EQUAL "${CODE}")
    message(FATAL_ERROR "${EXE} exited with '${status}', expected ${CODE}\n${report}")
endif()
string(REPLACE "@" ";" expected "${EXPECT}")
foreach(text ${expected})
    string(FIND "${report}" "${text}" at)
    if(at EQUAL -1)
        message(FATAL_ERROR "missing from the report: ${text}\n${report}")
    endif()
endforeach()
if(DEFINED REJECT)
    string(REPLACE "@" ";" rejected "${REJECT}")
    foreach(text ${rejected})
        string(FIND "${report}" "${text}" at)
        if(NOT at EQUAL -1)
            message(FATAL_ERROR "the report must not say: ${text}\n${report}")
        endif()
    endforeach()
endif()
message(STATUS "${report}")
