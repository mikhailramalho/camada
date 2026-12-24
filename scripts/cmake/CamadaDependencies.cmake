set(CAMADA_DOWNLOAD_DEPENDENCIES
    "OFF"
    CACHE
      STRING
      "Download missing solver dependencies during CMake configure: OFF, ALL, or PERMISSIVE"
)
set_property(CACHE CAMADA_DOWNLOAD_DEPENDENCIES PROPERTY STRINGS OFF ALL
                                                         PERMISSIVE)

if(NOT CAMADA_DOWNLOAD_DEPENDENCIES STREQUAL "OFF"
   AND NOT CAMADA_DOWNLOAD_DEPENDENCIES STREQUAL "ALL"
   AND NOT CAMADA_DOWNLOAD_DEPENDENCIES STREQUAL "PERMISSIVE")
  message(
    FATAL_ERROR
      "CAMADA_DOWNLOAD_DEPENDENCIES must be one of: OFF, ALL, PERMISSIVE")
endif()

set(CAMADA_DEPS_DIR
    "${PROJECT_BINARY_DIR}/deps"
    CACHE PATH "Directory used to store downloaded solver dependencies")
# A parent may declare the same cache entry empty (ESBMC does, with another
# meaning); the paths below would then land at the filesystem root.
if(NOT CAMADA_DEPS_DIR)
  set(CAMADA_DEPS_DIR "${PROJECT_BINARY_DIR}/deps")
endif()
set(CAMADA_DEPS_SRC_DIR
    "${CAMADA_DEPS_DIR}/src"
    CACHE PATH "Directory used to store downloaded solver sources")
set(CAMADA_DEPS_INSTALL_DIR
    "${CAMADA_DEPS_DIR}/install"
    CACHE PATH "Directory used to install downloaded solver dependencies")

# Z3 is built from source everywhere but Windows, in the variant Camada itself
# is built as: shared for a shared Camada (one Z3 runtime for the library, the
# tests and anyone mixing z3++ with Camada's Z3 backend), static for a static
# one (what the release tarballs ship). The 5.3.0 prebuilts (the release that
# moved Z3 to a CMake-only build) stopped shipping libz3.a on Linux and macOS,
# and a release that bundles a shared libz3 is not what Camada's tarballs are
# meant to be. 5.3.0 is also the first release with the fp.rem truncation and
# fp.fma rounding fixes. Windows keeps the prebuilt: it has always shipped
# libz3.lib + libz3.dll, and MSVC is not built from source here. Catch2 for the
# regression suite when no new-enough copy is installed. It is installed into
# the deps prefix like a solver, so a cached deps tree (CI) skips the build, and
# a bump here changes this file's hash, the CI cache key.
set(CAMADA_CATCH2_GIT_TAG
    "v3.16.1"
    CACHE STRING "Catch2 tag built when no suitable Catch2 is installed")
set(CAMADA_CATCH2_SHA256
    "d16bd1b8b2364918bd472cb216394acb93bde6784890df0d91bccfb3f28d777d"
    CACHE STRING "Expected SHA256 of the Catch2 source archive")

set(CAMADA_Z3_GIT_TAG
    "z3-5.5.0"
    CACHE STRING "Z3 tag built from source (every platform but Windows)")
set(CAMADA_Z3_SHA256
    "9de78863789c12a2ff50e6498634aee51590b022593cddbf03c5b645c53c9ff2"
    CACHE STRING "Expected SHA256 of the Z3 source archive")
# Z3's own build type, not Camada's: a Debug Z3 is dramatically slower, and a
# Debug Camada is for debugging Camada. Z3's API is plain C (z3++.h is thin
# inline wrappers), so the two need not match.
set(CAMADA_Z3_BUILD_TYPE
    "Release"
    CACHE STRING "CMake build type used when building Z3 from source")
set(CAMADA_Z3_WINDOWS_X86_64_URL
    "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-x64-win.zip"
    CACHE STRING
          "URL used to download the prebuilt Z3 archive for Windows x86_64")
set(CAMADA_CVC5_GIT_TAG
    "cvc5-1.5.0"
    CACHE STRING "CVC5 tag built from source against the shared CaDiCaL")
set(CAMADA_CVC5_SHA256
    "3a3b2de68c7600acafa5cb11af441f0055c6d338c97ac1266a48fd4e7da9b57f"
    CACHE STRING "Expected SHA256 of the CVC5 source archive")
# Baked into cadiback's config.hpp, which Camada writes itself; see
# camada_setup_cryptominisat_solver_deps.
set(CAMADA_CADIBACK_REVISION "69255f55e411207c4bdea02c6c2ab1ef29740ce1")
set(CAMADA_CADIBACK_SHA256
    "d7084360537ed1bf5159b0b58633fb9bf02e9dc3f24cb053ecbdfa4dc9fefb19")

# CVC5 is built from source (see camada_build_cvc5_from_source), so there are no
# prebuilt URLs to pin. It stays disabled on Windows, as it was under the
# prebuilt: that archive merged its dependencies into cvc5.lib without shipping
# the standalone .lib files its exported targets name.

# Three dependencies embed CaDiCaL: Bitwuzla, CVC5, and CryptoMiniSat (which STP
# pulls in). Any two in one binary is the same clash -- one definition survives
# the link while each library keeps the field offsets it was compiled with -- so
# Camada builds one CaDiCaL that CVC5 and CryptoMiniSat link, including when it
# is the only backend enabled. Bitwuzla needs CaDiCaL 3, which CVC5 does not
# support yet, so it keeps its own copy under a renamed namespace instead (see
# camada_build_bitwuzla_from_source). Each consumer's setup asks for it
# directly; camada_setup_shared_cadical() returns at once once the archive
# exists, so the first request builds it and the rest are cheap.
# BUILD_SHARED_LIBS does not avoid the clash: these arrive as static archives
# whichever way Camada is built, so every copy would land in libcamada.so too.

# CVC5 ships a patched CaDiCaL ("elevate"), Bitwuzla's prebuilt bundles stock
# CaDiCaL inside libbitwuzla.a. A static link of both keeps one definition of
# each of their ~1100 shared symbols while each library's code still computes
# member offsets from the headers it was compiled against -- cvc5 builds CaDiCaL
# with -DQUIET, which drops two members from the middle of CaDiCaL::Internal, so
# the survivor reads every later field at the wrong offset. Bitwuzla then sized
# a Walker allocation from garbage and asked for 8 GB. Source and flags are
# taken verbatim from cvc5's cmake/FindCaDiCaL.cmake so the two agree.
set(CAMADA_CADICAL_URL
    "https://github.com/arminbiere/cadical/archive/rel-2.1.3-elevate.tar.gz"
    CACHE STRING
          "URL of the CaDiCaL source shared by the CVC5 and STP backends")
set(CAMADA_CADICAL_SHA256
    "15e1e82f7f9a9da0e97070cb8ac41d5b32139f65d54f72d2ff84849b0466ef92"
    CACHE STRING "Expected SHA256 of the shared CaDiCaL source archive")

# Where the shared CaDiCaL lives. CAMADA_CADICAL_PREFIX is an install-style tree
# (lib/, include/cadical/) that CVC5 and FindSTP link from; it sits outside
# CAMADA_DEPS_INSTALL_DIR on purpose, because a second libcadical.a in the
# installed tree is exactly what check-duplicate-sat-engines.py rejects.
# CAMADA_CADICAL_SRC_DIR is the unpacked source, which CryptoMiniSat consumes
# directly as a sibling directory. The archive unpacks to cadical-<tag>/.
get_filename_component(_camada_cadical_archive_name "${CAMADA_CADICAL_URL}"
                       NAME)
string(REGEX REPLACE "\\.tar\\.gz$" "" _camada_cadical_tag
                     "${_camada_cadical_archive_name}")
set(CAMADA_CADICAL_PREFIX "${CAMADA_DEPS_DIR}/cadical")
set(CAMADA_CADICAL_LIB "${CAMADA_CADICAL_PREFIX}/lib/libcadical.a")
set(CAMADA_CADICAL_SRC_DIR
    "${CAMADA_DEPS_SRC_DIR}/cadical-${_camada_cadical_tag}")
# Captured here: inside a function this names the caller's directory.
set(CAMADA_DEPS_PATCH_DIR "${CMAKE_CURRENT_LIST_DIR}/patches")
set(CAMADA_BITWUZLA_GIT_TAG
    "0.11.1"
    CACHE STRING "Bitwuzla tag used when building it from source")
set(CAMADA_BITWUZLA_SHA256
    "592d0b33ac73f817df6a394b00d3483a2d3424f86527dc0caed5b7f5c23578fb"
    CACHE STRING "Expected SHA256 of the Bitwuzla source archive")

# Bitwuzla is always built from source (see camada_setup_bitwuzla), so there is
# no prebuilt URL to pin. It is not built on Windows: the Windows CI leg leaves
# it disabled, as ESBMC does.
set(CAMADA_MATHSAT_VERSION
    "5.6.20"
    CACHE STRING "MathSAT release version used for prebuilt downloads")
# The 5.6.17 macOS tarball was mispackaged (a plain ar archive of fat Mach-O
# members, which Apple's ld rejects), so macOS was pinned to 5.6.16 for a while.
# 5.6.19 ships the correct lipo format again (a fat file of two thin archives,
# verified by inspection), so the pin follows the main version. The separate
# variable stays: the macOS tarball is a single universal archive with its own
# naming scheme, and the next packaging accident will want to pin it
# independently again.
set(CAMADA_MATHSAT_MACOS_VERSION
    "${CAMADA_MATHSAT_VERSION}"
    CACHE STRING "MathSAT release version used for the macOS prebuilts")
set(CAMADA_MATHSAT_LINUX_X86_64_URL
    "https://mathsat.fbk.eu/release/mathsat-5.6.20-linux-x86_64.tar.gz"
    CACHE STRING "URL used to download MathSAT for Linux x86_64")
set(CAMADA_MATHSAT_LINUX_AARCH64_URL
    "https://mathsat.fbk.eu/release/mathsat-5.6.20-linux-aarch64.tar.gz"
    CACHE STRING "URL used to download MathSAT for Linux aarch64")
set(CAMADA_MATHSAT_MACOS_X86_64_URL
    "https://mathsat.fbk.eu/release/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos.tar.gz"
    CACHE STRING "URL used to download MathSAT for macOS x86_64")
set(CAMADA_MATHSAT_MACOS_ARM64_URL
    "https://mathsat.fbk.eu/release/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos.tar.gz"
    CACHE STRING "URL used to download MathSAT for macOS arm64")
# No Windows prebuilt for MathSAT: mathsat.h pulls in <gmp.h> and Camada calls
# mpq_*/mpz_* APIs directly, but Windows has no system GMP and the win64 vendor
# archive ships only the runtime gmp.dll, no headers.

function(camada_ensure_deps_dirs)
  file(MAKE_DIRECTORY "${CAMADA_DEPS_DIR}")
  file(MAKE_DIRECTORY "${CAMADA_DEPS_SRC_DIR}")
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}")
endfunction()

function(camada_should_download_dependency out_var is_permissive)
  if(CAMADA_DOWNLOAD_DEPENDENCIES STREQUAL "ALL")
    set(${out_var}
        TRUE
        PARENT_SCOPE)
    return()
  endif()

  if(CAMADA_DOWNLOAD_DEPENDENCIES STREQUAL "PERMISSIVE" AND is_permissive)
    set(${out_var}
        TRUE
        PARENT_SCOPE)
    return()
  endif()

  set(${out_var}
      FALSE
      PARENT_SCOPE)
endfunction()

function(camada_include_cpm)
  if(NOT COMMAND CPMAddPackage)
    if(POLICY CMP0169)
      cmake_policy(SET CMP0169 OLD)
    endif()
    include(CPM)
  endif()
endfunction()

function(camada_run_checked)
  set(options)
  set(one_value_args WORKING_DIRECTORY MESSAGE)
  set(multi_value_args COMMAND)
  cmake_parse_arguments(CAMADA_RUN "${options}" "${one_value_args}"
                        "${multi_value_args}" ${ARGN})

  if(CAMADA_RUN_MESSAGE)
    message(STATUS "${CAMADA_RUN_MESSAGE}")
  endif()

  string(REPLACE ";" " " command_string "${CAMADA_RUN_COMMAND}")
  execute_process(
    COMMAND ${CAMADA_RUN_COMMAND}
    WORKING_DIRECTORY "${CAMADA_RUN_WORKING_DIRECTORY}"
    RESULT_VARIABLE command_result
    OUTPUT_VARIABLE command_stdout
    ERROR_VARIABLE command_stderr)

  if(NOT command_result EQUAL 0)
    message(
      FATAL_ERROR
        "Command failed with exit code ${command_result}\nWorking directory: ${CAMADA_RUN_WORKING_DIRECTORY}\nCommand: ${command_string}\nstdout:\n${command_stdout}\nstderr:\n${command_stderr}"
    )
  endif()
endfunction()

# The parallel job count for a from-source build: the logical core count, at
# least 1. An unbounded parallel build starts every ready compile at once, and a
# few hundred concurrent compiler processes exhaust a small CI runner.
function(camada_job_count out_var)
  cmake_host_system_information(RESULT jobs QUERY NUMBER_OF_LOGICAL_CORES)
  if(NOT jobs OR jobs LESS 1)
    set(jobs 1)
  endif()
  set(${out_var}
      ${jobs}
      PARENT_SCOPE)
endfunction()

function(camada_find_gmp_header out_var)
  find_path(
    _camada_gmp_header_dir gmp.h
    HINTS ${CAMADA_DEPS_INSTALL_DIR} ${CMAKE_PREFIX_PATH} /opt/homebrew
          /usr/local
    PATH_SUFFIXES include)
  set(${out_var}
      "${_camada_gmp_header_dir}"
      PARENT_SCOPE)
  # find_path caches, so release the entry rather than leaving the lookup pinned
  # in CMakeCache.txt for the life of the build directory.
  unset(_camada_gmp_header_dir CACHE)
endfunction()

# Sets out_var to the linker flag that keeps a shared library's dynamic table to
# the patterns in symbols_file (one per line, # comments): a version script for
# GNU ld and lld, an -exported_symbols_list for Apple's linker. Both are
# generated from the one list so the platforms cannot drift. out_var_FILE gets
# the generated file, for LINK_DEPENDS. Empty on Windows, which exports nothing
# by default.
function(camada_exported_symbols_flag out_var symbols_file)
  set(${out_var}
      ""
      PARENT_SCOPE)
  if(WIN32)
    return()
  endif()
  file(STRINGS "${symbols_file}" patterns REGEX "^[^#]")
  get_filename_component(name "${symbols_file}" NAME_WE)
  if(APPLE)
    # Mach-O prefixes every C-level name with an underscore.
    list(TRANSFORM patterns PREPEND "_")
    list(JOIN patterns "\n" body)
    set(generated "${PROJECT_BINARY_DIR}/exports/${name}.exp")
    set(flag "-Wl,-exported_symbols_list,${generated}")
  else()
    list(JOIN patterns ";\n    " globals)
    set(body "{\n  global:\n    ${globals};\n  local:\n    *;\n};")
    set(generated "${PROJECT_BINARY_DIR}/exports/${name}.map")
    set(flag "-Wl,--version-script=${generated}")
  endif()
  # CONFIGURE rewrites only on change, so the library is not relinked on every
  # configure.
  file(CONFIGURE OUTPUT "${generated}" CONTENT "${body}\n" @ONLY)
  set(${out_var}
      "${flag}"
      PARENT_SCOPE)
  set(${out_var}_FILE
      "${generated}"
      PARENT_SCOPE)
endfunction()

function(camada_find_program_with_prefixes out_var program_name)
  string(TOUPPER "${program_name}" _camada_program_upper)
  set(_camada_program_cache_var "CAMADA_FOUND_PROGRAM_${_camada_program_upper}")
  unset(${_camada_program_cache_var} CACHE)
  find_program(
    ${_camada_program_cache_var} ${program_name}
    HINTS ${CMAKE_PREFIX_PATH} /opt/homebrew /usr/local
    PATH_SUFFIXES bin "opt/${program_name}/bin")
  set(${out_var}
      "${${_camada_program_cache_var}}"
      PARENT_SCOPE)
endfunction()

function(camada_download_file url output_path)
  get_filename_component(output_dir "${output_path}" DIRECTORY)
  file(MAKE_DIRECTORY "${output_dir}")

  if(EXISTS "${output_path}")
    file(SIZE "${output_path}" output_size)
    if(output_size GREATER 0)
      return()
    endif()
    file(REMOVE "${output_path}")
  endif()

  message(STATUS "Downloading ${url}")
  file(
    DOWNLOAD "${url}" "${output_path}"
    STATUS download_status
    LOG download_log
    SHOW_PROGRESS)
  list(GET download_status 0 download_status_code)
  list(GET download_status 1 download_status_message)

  if(download_status_code EQUAL 0)
    file(SIZE "${output_path}" output_size)
    if(output_size GREATER 0)
      return()
    endif()
    set(download_status_message
        "Downloaded file is empty after a successful transfer")
  endif()

  file(REMOVE "${output_path}")

  find_program(CAMADA_CURL_EXECUTABLE curl)
  if(CAMADA_CURL_EXECUTABLE)
    message(STATUS "Retrying download with curl for ${url}")
    execute_process(
      COMMAND ${CAMADA_CURL_EXECUTABLE} -L --fail --output "${output_path}"
              "${url}"
      RESULT_VARIABLE curl_result
      OUTPUT_VARIABLE curl_stdout
      ERROR_VARIABLE curl_stderr)

    if(curl_result EQUAL 0 AND EXISTS "${output_path}")
      file(SIZE "${output_path}" output_size)
      if(output_size GREATER 0)
        return()
      endif()
      file(REMOVE "${output_path}")
      set(curl_stderr "${curl_stderr}\nDownloaded file is empty")
    endif()

    message(
      FATAL_ERROR
        "Failed to download ${url}\nfile(DOWNLOAD): ${download_status_code} ${download_status_message}\n${download_log}\ncurl exit code: ${curl_result}\nstdout:\n${curl_stdout}\nstderr:\n${curl_stderr}"
    )
  endif()

  message(
    FATAL_ERROR
      "Failed to download ${url}\nfile(DOWNLOAD): ${download_status_code} ${download_status_message}\n${download_log}\nNo curl executable was found for a retry."
  )
endfunction()

function(camada_try_download_file url output_path result_var)
  get_filename_component(output_dir "${output_path}" DIRECTORY)
  file(MAKE_DIRECTORY "${output_dir}")

  if(EXISTS "${output_path}")
    file(SIZE "${output_path}" output_size)
    if(output_size GREATER 0)
      set(${result_var}
          TRUE
          PARENT_SCOPE)
      return()
    endif()
    file(REMOVE "${output_path}")
  endif()

  message(STATUS "Downloading ${url}")
  file(
    DOWNLOAD "${url}" "${output_path}"
    STATUS download_status
    LOG download_log
    SHOW_PROGRESS)
  list(GET download_status 0 download_status_code)
  list(GET download_status 1 download_status_message)

  if(download_status_code EQUAL 0)
    file(SIZE "${output_path}" output_size)
    if(output_size GREATER 0)
      set(${result_var}
          TRUE
          PARENT_SCOPE)
      return()
    endif()
    set(download_status_message
        "Downloaded file is empty after a successful transfer")
  endif()

  file(REMOVE "${output_path}")

  find_program(CAMADA_CURL_EXECUTABLE curl)
  if(CAMADA_CURL_EXECUTABLE)
    message(STATUS "Retrying download with curl for ${url}")
    execute_process(
      COMMAND ${CAMADA_CURL_EXECUTABLE} -L --fail --output "${output_path}"
              "${url}"
      RESULT_VARIABLE curl_result
      OUTPUT_VARIABLE curl_stdout
      ERROR_VARIABLE curl_stderr)

    if(curl_result EQUAL 0 AND EXISTS "${output_path}")
      file(SIZE "${output_path}" output_size)
      if(output_size GREATER 0)
        set(${result_var}
            TRUE
            PARENT_SCOPE)
        return()
      endif()
      file(REMOVE "${output_path}")
      set(curl_stderr "${curl_stderr}\nDownloaded file is empty")
    endif()

    message(
      WARNING
        "Failed to download ${url}\nfile(DOWNLOAD): ${download_status_code} ${download_status_message}\n${download_log}\ncurl exit code: ${curl_result}\nstdout:\n${curl_stdout}\nstderr:\n${curl_stderr}"
    )
    set(${result_var}
        FALSE
        PARENT_SCOPE)
    return()
  endif()

  message(
    WARNING
      "Failed to download ${url}\nfile(DOWNLOAD): ${download_status_code} ${download_status_message}\n${download_log}\nNo curl executable was found for a retry."
  )
  set(${result_var}
      FALSE
      PARENT_SCOPE)
endfunction()

function(camada_extract_archive)
  set(options)
  set(one_value_args ARCHIVE_PATH DESTINATION_DIR MARKER_PATH ARCHIVE_URL
                     SOURCE_DIR)
  cmake_parse_arguments(CAMADA_EXTRACT "${options}" "${one_value_args}" ""
                        ${ARGN})

  if(EXISTS "${CAMADA_EXTRACT_MARKER_PATH}")
    return()
  endif()

  set(_camada_extract_attempt 1)
  while(_camada_extract_attempt LESS_EQUAL 2)
    message(STATUS "Extracting ${CAMADA_EXTRACT_ARCHIVE_PATH}")
    if(CAMADA_EXTRACT_SOURCE_DIR)
      file(REMOVE_RECURSE "${CAMADA_EXTRACT_SOURCE_DIR}")
    endif()
    if(CAMADA_EXTRACT_ARCHIVE_PATH MATCHES "\\.zip$")
      set(_camada_extract_format_args --format=zip)
    else()
      unset(_camada_extract_format_args)
    endif()
    execute_process(
      COMMAND ${CMAKE_COMMAND} -E tar xf "${CAMADA_EXTRACT_ARCHIVE_PATH}"
              ${_camada_extract_format_args}
      WORKING_DIRECTORY "${CAMADA_EXTRACT_DESTINATION_DIR}"
      RESULT_VARIABLE _camada_extract_result
      OUTPUT_VARIABLE _camada_extract_stdout
      ERROR_VARIABLE _camada_extract_stderr)

    if(_camada_extract_result EQUAL 0 AND EXISTS
                                          "${CAMADA_EXTRACT_MARKER_PATH}")
      return()
    endif()

    if(_camada_extract_attempt EQUAL 2)
      message(
        FATAL_ERROR
          "Failed to extract ${CAMADA_EXTRACT_ARCHIVE_PATH}\nexit code: ${_camada_extract_result}\nstdout:\n${_camada_extract_stdout}\nstderr:\n${_camada_extract_stderr}"
      )
    endif()

    message(
      WARNING
        "Extraction failed for ${CAMADA_EXTRACT_ARCHIVE_PATH}. Removing cached archive and partial extraction, then retrying."
    )
    if(CAMADA_EXTRACT_SOURCE_DIR)
      file(REMOVE_RECURSE "${CAMADA_EXTRACT_SOURCE_DIR}")
    endif()
    file(REMOVE "${CAMADA_EXTRACT_ARCHIVE_PATH}")

    if(NOT CAMADA_EXTRACT_ARCHIVE_URL)
      message(
        FATAL_ERROR
          "Failed to extract ${CAMADA_EXTRACT_ARCHIVE_PATH} and no archive URL was provided for a retry."
      )
    endif()

    camada_download_file("${CAMADA_EXTRACT_ARCHIVE_URL}"
                         "${CAMADA_EXTRACT_ARCHIVE_PATH}")
    math(EXPR _camada_extract_attempt "${_camada_extract_attempt} + 1")
  endwhile()
endfunction()

function(camada_stage_prebuilt_tree source_dir)
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}")
  file(COPY "${source_dir}/" DESTINATION "${CAMADA_DEPS_INSTALL_DIR}")
endfunction()

function(camada_select_prebuilt_url output_var package_name)
  if(CMAKE_HOST_SYSTEM_NAME MATCHES "Linux")
    if(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64)$")
      if(DEFINED CAMADA_${package_name}_LINUX_X86_64_URL
         AND NOT CAMADA_${package_name}_LINUX_X86_64_URL STREQUAL "")
        set(${output_var}
            "${CAMADA_${package_name}_LINUX_X86_64_URL}"
            PARENT_SCOPE)
        return()
      endif()
    elseif(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(aarch64|arm64)$")
      if(DEFINED CAMADA_${package_name}_LINUX_AARCH64_URL
         AND NOT CAMADA_${package_name}_LINUX_AARCH64_URL STREQUAL "")
        set(${output_var}
            "${CAMADA_${package_name}_LINUX_AARCH64_URL}"
            PARENT_SCOPE)
        return()
      endif()
    endif()
  elseif(CMAKE_HOST_SYSTEM_NAME MATCHES "Darwin")
    if(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64)$")
      if(DEFINED CAMADA_${package_name}_MACOS_X86_64_URL
         AND NOT CAMADA_${package_name}_MACOS_X86_64_URL STREQUAL "")
        set(${output_var}
            "${CAMADA_${package_name}_MACOS_X86_64_URL}"
            PARENT_SCOPE)
        return()
      endif()
    elseif(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(aarch64|arm64)$")
      if(DEFINED CAMADA_${package_name}_MACOS_ARM64_URL
         AND NOT CAMADA_${package_name}_MACOS_ARM64_URL STREQUAL "")
        set(${output_var}
            "${CAMADA_${package_name}_MACOS_ARM64_URL}"
            PARENT_SCOPE)
        return()
      endif()
    endif()
  elseif(CMAKE_HOST_SYSTEM_NAME MATCHES "Windows")
    if(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(AMD64|x86_64|amd64)$")
      if(DEFINED CAMADA_${package_name}_WINDOWS_X86_64_URL
         AND NOT CAMADA_${package_name}_WINDOWS_X86_64_URL STREQUAL "")
        set(${output_var}
            "${CAMADA_${package_name}_WINDOWS_X86_64_URL}"
            PARENT_SCOPE)
        return()
      endif()
    endif()
  endif()

  message(
    FATAL_ERROR
      "No prebuilt ${package_name} archive configured for host system '${CMAKE_HOST_SYSTEM_NAME}' and processor '${CMAKE_HOST_SYSTEM_PROCESSOR}'"
  )
endfunction()

function(camada_select_mathsat_prebuilt_info output_url_var output_archive_var
         output_source_dir_var)
  if(CMAKE_HOST_SYSTEM_NAME MATCHES "Darwin")
    if(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64)$")
      set(${output_url_var}
          "${CAMADA_MATHSAT_MACOS_X86_64_URL}"
          PARENT_SCOPE)
      set(${output_archive_var}
          "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos.tar.gz"
          PARENT_SCOPE)
      set(${output_source_dir_var}
          "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos"
          PARENT_SCOPE)
      return()
    endif()
    if(CMAKE_HOST_SYSTEM_PROCESSOR MATCHES "^(aarch64|arm64)$")
      set(${output_url_var}
          "${CAMADA_MATHSAT_MACOS_ARM64_URL}"
          PARENT_SCOPE)
      set(${output_archive_var}
          "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos.tar.gz"
          PARENT_SCOPE)
      set(${output_source_dir_var}
          "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_MACOS_VERSION}-macos"
          PARENT_SCOPE)
      return()
    endif()
    message(
      FATAL_ERROR
        "No prebuilt MathSAT archive configured for host system '${CMAKE_HOST_SYSTEM_NAME}' and processor '${CMAKE_HOST_SYSTEM_PROCESSOR}'"
    )
  endif()

  if(CMAKE_HOST_SYSTEM_NAME MATCHES "Linux" AND CMAKE_HOST_SYSTEM_PROCESSOR
                                                MATCHES "^(x86_64|amd64)$")
    set(${output_url_var}
        "${CAMADA_MATHSAT_LINUX_X86_64_URL}"
        PARENT_SCOPE)
    set(${output_archive_var}
        "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_VERSION}-linux-x86_64.tar.gz"
        PARENT_SCOPE)
    set(${output_source_dir_var}
        "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_VERSION}-linux-x86_64"
        PARENT_SCOPE)
    return()
  endif()

  if(CMAKE_HOST_SYSTEM_NAME MATCHES "Linux" AND CMAKE_HOST_SYSTEM_PROCESSOR
                                                MATCHES "^(aarch64|arm64)$")
    set(${output_url_var}
        "${CAMADA_MATHSAT_LINUX_AARCH64_URL}"
        PARENT_SCOPE)
    set(${output_archive_var}
        "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_VERSION}-linux-aarch64.tar.gz"
        PARENT_SCOPE)
    set(${output_source_dir_var}
        "${CAMADA_DEPS_SRC_DIR}/mathsat-${CAMADA_MATHSAT_VERSION}-linux-aarch64"
        PARENT_SCOPE)
    return()
  endif()

  message(
    FATAL_ERROR
      "No prebuilt MathSAT archive configured for host system '${CMAKE_HOST_SYSTEM_NAME}' and processor '${CMAKE_HOST_SYSTEM_PROCESSOR}'"
  )
endfunction()

# Fetches a source tree at one tag or commit. A tarball rather than a clone: the
# whole history is downloaded otherwise for a single revision, and CVC5's is
# over 200k objects. GitHub serves archive/<ref>.tar.gz for a tag or a commit
# SHA alike, so every caller converts unchanged.
#
# Tarballs carry no submodules. The only caller that had any is CryptoMiniSat,
# whose four are test utilities (OutputCheck, cnf-utils, sha1-sat, licensecheck)
# referenced from tests/ and never from the library build.
function(camada_fetch_git_source package_name repository git_tag out_var sha256)
  camada_include_cpm()
  set(FETCHCONTENT_QUIET FALSE)
  # Every archive is pinned by SHA256. A clone verified the object against the
  # ref; a tarball has no such check, and a tag can be repointed at different
  # content. A full commit SHA is content-addressed already, but the tarball
  # GitHub builds from it is not checked, so pin it as well.
  if(NOT sha256)
    message(FATAL_ERROR "No SHA256 pinned for ${repository}@${git_tag}")
  endif()
  cpmaddpackage(
    NAME
    ${package_name}
    DOWNLOAD_ONLY
    YES
    URL
    "https://github.com/${repository}/archive/${git_tag}.tar.gz"
    URL_HASH
    SHA256=${sha256})
  set(${out_var}
      "${${package_name}_SOURCE_DIR}"
      PARENT_SCOPE)
endfunction()

function(camada_prepare_cryptominisat_dependency_layout dependency_dir
         fetched_source_dir)
  if(EXISTS "${dependency_dir}" OR IS_SYMLINK "${dependency_dir}")
    file(REMOVE_RECURSE "${dependency_dir}")
  endif()

  execute_process(
    COMMAND ${CMAKE_COMMAND} -E create_symlink "${fetched_source_dir}"
            "${dependency_dir}"
    RESULT_VARIABLE symlink_result
    OUTPUT_QUIET ERROR_QUIET)
  if(NOT symlink_result EQUAL 0)
    file(COPY "${fetched_source_dir}" DESTINATION "${dependency_dir}/..")
    get_filename_component(dependency_name "${dependency_dir}" NAME)
    set(copied_dependency_dir "${dependency_dir}/../${dependency_name}")
    if(NOT copied_dependency_dir STREQUAL dependency_dir)
      file(RENAME "${copied_dependency_dir}" "${dependency_dir}")
    endif()
  endif()
endfunction()

# CMS 5.11.x finds CaDiCaL only as a sibling of its own source tree --
# find_library(cadical PATHS ../cadical/build/) -- and CadiBack compiles against
# ../cadical/src, so the sibling is a link to the shared source tree. CMS and
# the CadiBack commit pinned below use public CaDiCaL::Solver API only.
#
# ponytail: sibling-directory contract, because 5.11.22 has no cadical_DIR. The
# upgrade path is cadical_DIR, once a CMS release exists that does not need
# meelgroup's fork: 5.14.7 onward already have the variable, but also call
# CadiBack::doit() with arguments that need the fork's get_eqiv_lits.
function(camada_setup_cryptominisat_solver_deps cms_source_dir)
  get_filename_component(cms_parent_dir "${cms_source_dir}" DIRECTORY)
  set(cms_cadical_dir "${cms_parent_dir}/cadical")
  set(cms_cadiback_dir "${cms_parent_dir}/cadiback")

  # Above the guard, not inside it: the sibling link can already exist while the
  # archive it points at has been deleted, and the link line below names that
  # archive either way. A current build returns after two EXISTS.
  camada_setup_shared_cadical()
  if(NOT EXISTS "${cms_cadical_dir}/build/libcadical.a")
    camada_prepare_cryptominisat_dependency_layout("${cms_cadical_dir}"
                                                   "${CAMADA_CADICAL_SRC_DIR}")
  endif()

  if(NOT EXISTS "${cms_cadiback_dir}/libcadiback.a")
    # The 'mate' branch CMS 5.11.22 documents no longer exists; this is the last
    # contemporary main commit whose CadiBack::doit() signature still matches
    # CMS 5.11.22's backbone.cpp (2024-06-07).
    camada_fetch_git_source(
      cryptominisat_cadiback meelgroup/cadiback "${CAMADA_CADIBACK_REVISION}"
      cms_cadiback_source_dir "${CAMADA_CADIBACK_SHA256}")
    camada_prepare_cryptominisat_dependency_layout("${cms_cadiback_dir}"
                                                   "${cms_cadiback_source_dir}")
    camada_run_checked(
      WORKING_DIRECTORY
      "${cms_cadiback_dir}"
      MESSAGE
      "Configuring CryptoMiniSat CadiBack"
      COMMAND
      ${CMAKE_COMMAND}
      -E
      env
      "CXXFLAGS=-fPIC"
      ./configure)
    # config.hpp is written here rather than by `make config.hpp`, which runs
    # ./generate: that script reads the commit out of .git, and a source tarball
    # has none ("generate: error: could not find '.git' directory"). All three
    # defines are known without it -- the version from cadiback's VERSION file,
    # the commit from the revision pinned above. BUILD only reaches a banner
    # line ("Compiled with '%s'"), so it names the compiler rather than scraping
    # the makefile's COMPILE flags for a string nothing parses.
    #
    # It also settles a macOS problem the generate path needed a workaround for:
    # cadiback's plain-text VERSION file collides with libc++'s <version> on a
    # case-insensitive filesystem, because Apple Clang searches the compilation
    # directory for angle-bracket includes. Nothing reads the file now, so it is
    # emptied outright instead of being emptied after generate had run. VERSION
    # is emptied before config.hpp is written, and config.hpp written last:
    # cadiback's rule is `config.hpp: generate VERSION makefile`, so leaving
    # VERSION the newer file sends make back through ./generate, which fails
    # outright on a tarball. The comment marker also identifies a tree that has
    # already been through here, whose VERSION no longer holds a version to
    # read.
    set(cms_cadiback_marker "// Emptied by Camada")
    file(READ "${cms_cadiback_dir}/VERSION" cms_cadiback_version)
    string(STRIP "${cms_cadiback_version}" cms_cadiback_version)
    if(cms_cadiback_version MATCHES "^${cms_cadiback_marker}")
      file(STRINGS "${cms_cadiback_dir}/config.hpp" cms_cadiback_version_line
           REGEX "^#define VERSION ")
      string(REGEX REPLACE "^#define VERSION \"(.*)\"$" "\\1"
                           cms_cadiback_version "${cms_cadiback_version_line}")
    endif()
    file(WRITE "${cms_cadiback_dir}/VERSION"
         "${cms_cadiback_marker}: shadows libc++'s <version> on macOS.\n")
    file(
      WRITE "${cms_cadiback_dir}/config.hpp"
      "#define VERSION \"${cms_cadiback_version}\"\n#define GITID \"${CAMADA_CADIBACK_REVISION}\"\n#define BUILD \"${CMAKE_CXX_COMPILER_ID} ${CMAKE_CXX_COMPILER_VERSION}\"\n"
    )

    camada_run_checked(
      WORKING_DIRECTORY
      "${cms_cadiback_dir}"
      MESSAGE
      "Building CryptoMiniSat CadiBack"
      COMMAND
      make
      -j
      libcadiback.a)
  endif()
endfunction()

function(camada_setup_cryptominisat)
  set(cms_config
      "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cryptominisat5/cryptominisat5Config.cmake"
  )
  camada_setup_shared_cadical()
  if(EXISTS "${cms_config}")
    return()
  endif()

  camada_ensure_deps_dirs()
  file(
    REMOVE_RECURSE
    "${CMAKE_BINARY_DIR}/_deps/cryptominisatsrc-src"
    "${CMAKE_BINARY_DIR}/_deps/cryptominisatsrc-subbuild"
    "${CMAKE_BINARY_DIR}/_deps/cryptominisat_cadical-src"
    "${CMAKE_BINARY_DIR}/_deps/cryptominisat_cadical-subbuild"
    "${CMAKE_BINARY_DIR}/_deps/cryptominisat_cadiback-src"
    "${CMAKE_BINARY_DIR}/_deps/cryptominisat_cadiback-subbuild"
    "${CMAKE_BINARY_DIR}/_deps/cadical"
    "${CMAKE_BINARY_DIR}/_deps/cadiback")
  # 5.11.22 is the version STP 2.4.0 bumped its CI to (stp/stp#493).
  camada_fetch_git_source(
    cryptominisatsrc msoos/cryptominisat 5.11.22 cms_source_dir
    e39f3a066a979e6033efb95b8732912a0888654aabc375b999ad85674c7abf44)
  camada_setup_cryptominisat_solver_deps("${cms_source_dir}")
  get_filename_component(cms_parent_dir "${cms_source_dir}" DIRECTORY)

  set(cms_build_dir "${cms_source_dir}/build")
  file(REMOVE_RECURSE "${cms_build_dir}")
  file(MAKE_DIRECTORY "${cms_build_dir}")

  camada_run_checked(
    WORKING_DIRECTORY
    "${cms_build_dir}"
    MESSAGE
    "Configuring CryptoMiniSat"
    COMMAND
    ${CMAKE_COMMAND}
    ..
    -GNinja
    -DENABLE_ASSERTIONS=OFF
    -DBUILD_SHARED_LIBS=OFF
    -DNOZLIB=ON
    -DCMAKE_POLICY_VERSION_MINIMUM=3.5
    -DCMAKE_BUILD_TYPE=Release
    # Pin the flags empty rather than inherit CXXFLAGS from the environment:
    # CadiBack's configure hardcodes its own compile line, so a flag that
    # changes mangling (-D_GLIBCXX_DEBUG, -stdlib=libc++) would reach CMS and
    # not CadiBack, and the two would fail to link together.
    -DCMAKE_CXX_FLAGS=
    -DCMAKE_INSTALL_PREFIX=${CAMADA_DEPS_INSTALL_DIR})
  camada_run_checked(WORKING_DIRECTORY "${cms_build_dir}" MESSAGE
                     "Building CryptoMiniSat" COMMAND ninja)
  camada_run_checked(
    WORKING_DIRECTORY
    "${cms_build_dir}"
    MESSAGE
    "Installing CryptoMiniSat"
    COMMAND
    ninja
    install)

  set(cms_cadiback_lib "${cms_parent_dir}/cadiback/libcadiback.a")
  # Every consumer links the one shared CaDiCaL; only CadiBack is staged, and
  # FindSTP.cmake links it after libcryptominisat5.a.
  file(COPY_FILE "${cms_cadiback_lib}"
       "${CAMADA_DEPS_INSTALL_DIR}/lib/libcadiback.a")
  file(
    APPEND "${cms_config}"
    "\nset(CRYPTOMINISAT5_STATIC_LIBRARIES_DEPS \"${CAMADA_DEPS_INSTALL_DIR}/lib/libcadiback.a;${CAMADA_CADICAL_LIB}\")\n"
  )

  # CMS's install exports cadical/cadiback CMake packages whose archives are
  # never installed, and hardcodes their absolute build-tree paths in the
  # cryptominisat5 export; STP's find_package trips over both. The staged
  # CadiBack and the shared CaDiCaL replace them, so scrub the references.
  file(REMOVE_RECURSE "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cadiback"
       "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cadical")
  set(cms_targets_file
      "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cryptominisat5/cryptominisat5Targets.cmake"
  )
  file(READ "${cms_targets_file}" cms_targets_contents)
  string(REGEX REPLACE ";?[^;\"]*libcadi(back|cal)\\.a" "" cms_targets_contents
                       "${cms_targets_contents}")
  file(WRITE "${cms_targets_file}" "${cms_targets_contents}")

  file(REMOVE "${CAMADA_DEPS_INSTALL_DIR}/lib/libcadical-cms.a")
endfunction()

# One GMP for the whole build, and Camada always builds it.
#
# Using the system copy looks tempting, since CVC5 and the MathSAT prebuilt
# already resolve GMP against it. But Yices absorbs GMP statically into
# libyices.so, and a distribution's libgmp.a is normally compiled without -fPIC,
# so that link fails with "relocation R_X86_64_PC32 against symbol
# `__gmp_free_func' can not be used when making a shared object".
#
# Detecting which copies are safe was tried and dropped: try_compile and try_run
# only link the members they reference, so both accepted the archive Yices then
# rejected, even under --whole-archive; reading relocations does separate them,
# but only by parsing GNU objdump and ELF relocation names, which do not carry
# to macOS, where all four GMP-using backends are enabled.
#
# Building unconditionally is predictable everywhere and puts one archive on the
# link line instead of two, which is the whole point.

function(camada_gmp_library out_var)
  # Stages the archive if it is not there yet, so the path always exists by the
  # time a caller links it; a caller given only a path would otherwise fall back
  # to whatever a search happens to find.
  #
  # Gated like every other dependency: building GMP is a download, and
  # CAMADA_DOWNLOAD_DEPENDENCIES=OFF -- the default -- means the host provides
  # its own. Falling back to a plain search there keeps an air-gapped or
  # distro-packaged configure working, as it did before GMP was centralised. It
  # is permissive because GMP is a transitive dependency of the backends rather
  # than a backend a user asked for.
  camada_should_download_dependency(_camada_gmp_download TRUE)
  if(_camada_gmp_download)
    camada_setup_gmp()
    set(${out_var}
        "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmp.a"
        PARENT_SCOPE)
    return()
  endif()

  if(EXISTS "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmp.a")
    set(${out_var}
        "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmp.a"
        PARENT_SCOPE)
    return()
  endif()
  find_library(_camada_gmp_system NAMES gmp)
  set(${out_var}
      "${_camada_gmp_system}"
      PARENT_SCOPE)
  unset(_camada_gmp_system CACHE)
endfunction()

function(camada_setup_gmp)
  set(gmp_lib "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmp.a")
  set(gmp_header "${CAMADA_DEPS_INSTALL_DIR}/include/gmp.h")
  # CVC5 needs the C++ bindings, so a tree staged without them is rebuilt.
  if(EXISTS "${gmp_lib}"
     AND EXISTS "${gmp_header}"
     AND EXISTS "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmpxx.a")
    return()
  endif()

  camada_find_gmp_header(_camada_system_gmp_include_dir)
  if(EXISTS "${gmp_lib}"
     AND NOT EXISTS "${gmp_header}"
     AND _camada_system_gmp_include_dir)
    file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/include")
    execute_process(
      COMMAND ${CMAKE_COMMAND} -E create_symlink
              "${_camada_system_gmp_include_dir}/gmp.h" "${gmp_header}")
    return()
  endif()

  camada_ensure_deps_dirs()
  # The full SHA, not the abbreviation: GitHub resolves a prefix server-side, so
  # it could stop being unambiguous. The mirror is not upstream, hence the hash.
  camada_fetch_git_source(
    gmpsrc gmp-mirror/gmp 141ed4f98a50e4a3c1a95a1758cb599b7499ac39
    gmp_source_dir
    53b961ec4277f5d12f02a6d1cf26c7d1578198625c52a114885a88f12c1855f4)

  camada_run_checked(
    WORKING_DIRECTORY
    "${gmp_source_dir}"
    MESSAGE
    "Preparing GMP"
    COMMAND
    autoreconf
    -fi)
  camada_run_checked(
    WORKING_DIRECTORY
    "${gmp_source_dir}"
    MESSAGE
    "Configuring GMP"
    COMMAND
    ./configure
    --prefix=${CAMADA_DEPS_INSTALL_DIR}
    --disable-shared
    # libgmpxx, for CVC5: without it CVC5 takes the system GMP's headers.
    --enable-cxx
    ABI=64
    # -std=gnu17: GCC 14 defaults to C23, where GMP's own "long long
    # reliability" probe no longer compiles -- it declares `void g(){}` and then
    # calls it with six arguments, which C23 rejects outright. Every compiler
    # probe then fails and configure stops with "could not find a working
    # compiler", so a host without a system GMP could not build any backend that
    # needs one.
    CFLAGS=-fPIC\ -std=gnu17
    CXXFLAGS=-fPIC
    CPPFLAGS=-DPIC)
  camada_run_checked(
    WORKING_DIRECTORY
    "${gmp_source_dir}/doc"
    MESSAGE
    "Preparing GMP docs"
    COMMAND
    make
    stamp-vti)
  camada_run_checked(
    WORKING_DIRECTORY
    "${gmp_source_dir}"
    MESSAGE
    "Building GMP"
    COMMAND
    make
    -j)
  camada_run_checked(
    WORKING_DIRECTORY
    "${gmp_source_dir}"
    MESSAGE
    "Installing GMP"
    COMMAND
    make
    install)

  camada_find_gmp_header(_camada_system_gmp_include_dir)
  if(NOT EXISTS "${gmp_header}" AND _camada_system_gmp_include_dir)
    file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/include")
    execute_process(
      COMMAND ${CMAKE_COMMAND} -E create_symlink
              "${_camada_system_gmp_include_dir}/gmp.h" "${gmp_header}")
  endif()
endfunction()

# Bitwuzla's MPFR, built against the GMP above. A system MPFR is linked against
# the system GMP, so it loads that copy at run time next to the static one
# Bitwuzla calls, and both work on the same mpz/mpfr objects.
function(camada_setup_mpfr)
  if(EXISTS "${CAMADA_DEPS_INSTALL_DIR}/lib/libmpfr.a")
    return()
  endif()
  camada_setup_gmp()
  camada_ensure_deps_dirs()
  camada_include_cpm()
  cpmaddpackage(
    NAME
    mpfr
    DOWNLOAD_ONLY
    YES
    URL
    "https://ftp.gnu.org/gnu/mpfr/mpfr-4.2.2.tar.xz"
    URL_HASH
    SHA256=b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01
    # Keep the archive's timestamps: extracted at the current time, configure.ac
    # looks newer than configure and make reruns the release's automake.
    DOWNLOAD_EXTRACT_TIMESTAMP
    TRUE)

  camada_run_checked(
    WORKING_DIRECTORY
    "${mpfr_SOURCE_DIR}"
    MESSAGE
    "Configuring MPFR"
    COMMAND
    ./configure
    --prefix=${CAMADA_DEPS_INSTALL_DIR}
    --disable-shared
    --with-gmp=${CAMADA_DEPS_INSTALL_DIR}
    CFLAGS=-fPIC)
  camada_run_checked(
    WORKING_DIRECTORY
    "${mpfr_SOURCE_DIR}"
    MESSAGE
    "Building MPFR"
    COMMAND
    make
    -j)
  camada_run_checked(
    WORKING_DIRECTORY
    "${mpfr_SOURCE_DIR}"
    MESSAGE
    "Installing MPFR"
    COMMAND
    make
    install)
endfunction()

function(camada_setup_minisat)
  set(minisat_config
      "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/minisat/minisatConfig.cmake")
  if(EXISTS "${minisat_config}")
    return()
  endif()

  camada_ensure_deps_dirs()
  camada_fetch_git_source(
    minisatsrc msoos/minisat 2.2.1 minisat_source_dir
    2cd8e9282d0f50f6bdac2cd001c95f66c1de9b2dec61391652c68729c347290f)
  set(minisat_prefix "${CAMADA_DEPS_INSTALL_DIR}")

  if(APPLE)
    set(minisat_system_cc "${minisat_source_dir}/minisat/utils/System.cc")
    if(EXISTS "${minisat_system_cc}")
      file(READ "${minisat_system_cc}" minisat_system_cc_contents)
      string(
        REPLACE
          "double Minisat::memUsedPeak() { return memUsed(); }"
          "double Minisat::memUsedPeak(bool strictlyPeak) { (void)strictlyPeak; return memUsed(); }"
          minisat_system_cc_contents
          "${minisat_system_cc_contents}")
      file(WRITE "${minisat_system_cc}" "${minisat_system_cc_contents}")
    endif()
  endif()

  camada_run_checked(
    WORKING_DIRECTORY
    "${minisat_source_dir}"
    MESSAGE
    "Configuring Minisat"
    COMMAND
    make
    config
    BUILD_DIR=build
    prefix=${minisat_prefix})
  camada_run_checked(
    WORKING_DIRECTORY
    "${minisat_source_dir}"
    MESSAGE
    "Building Minisat"
    COMMAND
    make
    -j
    CXXFLAGS=-fPIC
    build/release/lib/libminisat.a)

  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/lib")
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/include")
  file(COPY "${minisat_source_dir}/build/release/lib/libminisat.a"
       DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/lib")
  file(COPY "${minisat_source_dir}/minisat"
       DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/include")

  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/minisat")
  file(
    WRITE "${minisat_config}"
    "if(NOT TARGET minisat)\n  add_library(minisat STATIC IMPORTED)\n  set_target_properties(minisat PROPERTIES IMPORTED_LOCATION \"${CAMADA_DEPS_INSTALL_DIR}/lib/libminisat.a\" INTERFACE_INCLUDE_DIRECTORIES \"${CAMADA_DEPS_INSTALL_DIR}/include\")\nendif()\n"
  )
endfunction()

# Builds the CaDiCaL that CVC5 and STP link against, with the same source and
# flags CVC5's own recipe uses (cmake/FindCaDiCaL.cmake). -DQUIET in particular
# is load-bearing: it changes CaDiCaL::Internal's layout, so a CaDiCaL built
# without it is not interchangeable with CVC5's.
function(camada_setup_shared_cadical)
  set(cadical_prefix "${CAMADA_CADICAL_PREFIX}")
  set(cadical_lib "${CAMADA_CADICAL_LIB}")
  set(cadical_header "${cadical_prefix}/include/cadical/cadical.hpp")
  if(EXISTS "${cadical_lib}" AND EXISTS "${cadical_header}")
    return()
  endif()

  camada_ensure_deps_dirs()
  get_filename_component(cadical_archive_name "${CAMADA_CADICAL_URL}" NAME)
  set(cadical_archive "${CAMADA_DEPS_SRC_DIR}/${cadical_archive_name}")

  camada_download_file("${CAMADA_CADICAL_URL}" "${cadical_archive}")
  file(SHA256 "${cadical_archive}" cadical_actual_sha256)
  if(NOT cadical_actual_sha256 STREQUAL CAMADA_CADICAL_SHA256)
    message(
      FATAL_ERROR
        "CaDiCaL archive checksum mismatch.\nURL: ${CAMADA_CADICAL_URL}\nExpected: ${CAMADA_CADICAL_SHA256}\nActual:   ${cadical_actual_sha256}"
    )
  endif()

  # cmake -E tar cannot strip a leading component, so extract into the
  # cadical-<tag>/ directory the archive carries.
  set(cadical_source_dir "${CAMADA_CADICAL_SRC_DIR}")
  camada_extract_archive(
    ARCHIVE_PATH
    "${cadical_archive}"
    DESTINATION_DIR
    "${CAMADA_DEPS_SRC_DIR}"
    MARKER_PATH
    "${cadical_source_dir}/makefile.in"
    ARCHIVE_URL
    "${CAMADA_CADICAL_URL}"
    SOURCE_DIR
    "${cadical_source_dir}")

  # CVC5's flags, including the same feature probes: CaDiCaL guards these calls
  # on the macros instead of detecting them, so a platform without closefrom()
  # (macOS) fails to compile without -DNCLOSEFROM. -DQUIET is the load-bearing
  # one for ABI compatibility and is not conditional. check_cxx_symbol_exists,
  # not check_symbol_exists: Camada enables C as well as C++, so the plain form
  # compiles the probe as C, where <cstdio> does not exist and every probe
  # fails. CaDiCaL is C++, so ask the C++ compiler.
  include(CheckCXXSymbolExists)
  set(cadical_cxxflags "-fPIC -O3 -DNDEBUG -DQUIET -std=c++11")
  check_cxx_symbol_exists("getc_unlocked" "cstdio"
                          CAMADA_CADICAL_HAVE_UNLOCKED_IO)
  if(NOT CAMADA_CADICAL_HAVE_UNLOCKED_IO)
    string(APPEND cadical_cxxflags " -DNUNLOCKED")
  endif()
  check_cxx_symbol_exists("closefrom" "fcntl.h" CAMADA_CADICAL_HAVE_CLOSEFROM)
  if(NOT CAMADA_CADICAL_HAVE_CLOSEFROM)
    string(APPEND cadical_cxxflags " -DNCLOSEFROM")
  endif()
  # macOS headers are not necessarily under /usr/include any more.
  if(CMAKE_OSX_SYSROOT)
    string(APPEND cadical_cxxflags
           " ${CMAKE_CXX_SYSROOT_FLAG} ${CMAKE_OSX_SYSROOT}")
  endif()

  # CaDiCaL's configure script is avoided the same way CVC5 avoids it: the
  # makefile template is instantiated directly, which also keeps the flags under
  # our control rather than the script's.
  set(cadical_build_dir "${cadical_source_dir}/build")
  file(MAKE_DIRECTORY "${cadical_build_dir}")
  file(READ "${cadical_source_dir}/makefile.in" cadical_makefile)
  string(REPLACE "@CXX@" "${CMAKE_CXX_COMPILER}" cadical_makefile
                 "${cadical_makefile}")
  string(REPLACE "@CXXFLAGS@" "${cadical_cxxflags}" cadical_makefile
                 "${cadical_makefile}")
  string(REPLACE "@ROOT@" "${cadical_source_dir}" cadical_makefile
                 "${cadical_makefile}")
  string(REPLACE "@CONTRIB@" "no" cadical_makefile "${cadical_makefile}")
  file(WRITE "${cadical_build_dir}/makefile" "${cadical_makefile}")

  camada_run_checked(
    WORKING_DIRECTORY
    "${cadical_build_dir}"
    MESSAGE
    "Building CaDiCaL"
    COMMAND
    make
    -j
    libcadical.a)

  file(MAKE_DIRECTORY "${cadical_prefix}/lib")
  file(MAKE_DIRECTORY "${cadical_prefix}/include/cadical")
  file(COPY "${cadical_build_dir}/libcadical.a"
       DESTINATION "${cadical_prefix}/lib")
  file(COPY "${cadical_source_dir}/src/cadical.hpp"
            "${cadical_source_dir}/src/tracer.hpp"
       DESTINATION "${cadical_prefix}/include/cadical")
endfunction()

# Builds Bitwuzla from source with its bundled CaDiCaL. Bitwuzla 0.10 needs
# CaDiCaL 3 and patches its copy, while CVC5 only builds against 2.1.3, so the
# two cannot share one. Two copies under one name are the layout clash described
# above, so Bitwuzla and its CaDiCaL are compiled with the CaDiCaL namespace
# renamed: every C++ symbol of this copy gets a different mangled name and the
# linker cannot mix the two. Reap is the one CaDiCaL class outside the
# namespace, so it is renamed too. CaDiCaL's C API (ccadical_*, ipasir_*) keeps
# its names, but nothing in Camada calls it, so those objects are never linked.
function(camada_build_bitwuzla_from_source)
  camada_find_program_with_prefixes(meson_program meson)
  camada_find_program_with_prefixes(ninja_program ninja)
  if(NOT meson_program OR NOT ninja_program)
    message(
      FATAL_ERROR
        "Building Bitwuzla from source needs meson and ninja on PATH; install them or disable the Bitwuzla backend."
    )
  endif()

  camada_fetch_git_source(
    bitwuzlasrc bitwuzla/bitwuzla "${CAMADA_BITWUZLA_GIT_TAG}"
    bitwuzla_source_dir "${CAMADA_BITWUZLA_SHA256}")
  set(bitwuzla_build_dir "${bitwuzla_source_dir}/build-camada")
  file(REMOVE_RECURSE "${bitwuzla_build_dir}")

  # Bitwuzla looks for a system CaDiCaL with find_library, then pkg-config, then
  # its bundled one, and stops if it finds one older than 3.0.
  # --force-fallback-for covers pkg-config but cannot skip a find_library
  # lookup, so that one names a library that does not exist.
  set(bitwuzla_meson "${bitwuzla_source_dir}/src/meson.build")
  file(READ "${bitwuzla_meson}" bitwuzla_meson_text)
  string(REPLACE "cpp_compiler.find_library('cadical',"
                 "cpp_compiler.find_library('camada-bundled-cadical-only',"
                 bitwuzla_meson_patched "${bitwuzla_meson_text}")
  if(bitwuzla_meson_patched STREQUAL bitwuzla_meson_text
     AND NOT bitwuzla_meson_text MATCHES "camada-bundled-cadical-only")
    message(
      FATAL_ERROR
        "Could not find Bitwuzla's CaDiCaL lookup in ${bitwuzla_meson}; the recipe needs updating for this Bitwuzla version."
    )
  endif()
  file(WRITE "${bitwuzla_meson}" "${bitwuzla_meson_patched}")

  # Adds FP_TO_IEEE_BV, which upstream lacks (bitwuzla/bitwuzla#227). The source
  # tree is reused across configures, so skip it when already applied.
  find_program(patch_program patch REQUIRED)
  set(bitwuzla_patch "${CAMADA_DEPS_PATCH_DIR}/bitwuzla-fp-to-ieee-bv.patch")
  execute_process(
    COMMAND ${patch_program} -p1 -R --dry-run -s -f -i "${bitwuzla_patch}"
    WORKING_DIRECTORY "${bitwuzla_source_dir}"
    RESULT_VARIABLE bitwuzla_patch_applied
    OUTPUT_QUIET ERROR_QUIET)
  if(NOT bitwuzla_patch_applied EQUAL 0)
    execute_process(
      COMMAND ${patch_program} -p1 -N -s -i "${bitwuzla_patch}"
      WORKING_DIRECTORY "${bitwuzla_source_dir}"
      RESULT_VARIABLE bitwuzla_patch_result)
    if(NOT bitwuzla_patch_result EQUAL 0)
      message(
        FATAL_ERROR
          "Could not apply ${bitwuzla_patch} to Bitwuzla ${CAMADA_BITWUZLA_GIT_TAG}; the patch needs updating for this version."
      )
    endif()
  endif()

  # gmp.pc and mpfr.pc of our own GMP and MPFR, ahead of the system's.
  camada_setup_mpfr()
  set(saved_pkg_config_path "$ENV{PKG_CONFIG_PATH}")
  if(saved_pkg_config_path)
    set(ENV{PKG_CONFIG_PATH}
        "${CAMADA_DEPS_INSTALL_DIR}/lib/pkgconfig:${saved_pkg_config_path}")
  else()
    set(ENV{PKG_CONFIG_PATH} "${CAMADA_DEPS_INSTALL_DIR}/lib/pkgconfig")
  endif()

  # cpp_args reaches the CaDiCaL subproject too, which is what renames it.
  # Bitwuzla's own sources use neither name.
  camada_run_checked(
    WORKING_DIRECTORY
    "${bitwuzla_source_dir}"
    MESSAGE
    "Configuring Bitwuzla"
    COMMAND
    "${meson_program}"
    setup
    "${bitwuzla_build_dir}"
    "--prefix=${CAMADA_DEPS_INSTALL_DIR}"
    "--default-library=static"
    "--buildtype=release"
    --force-fallback-for=cadical
    "-Dcpp_args=['-DCaDiCaL=CamadaBzlaCaDiCaL','-DReap=CamadaBzlaReap']"
    -Dcadical=true
    -Dkissat=false
    -Dcryptominisat=false
    -Dgimsatul=false
    -Dtesting=disabled)

  camada_run_checked(WORKING_DIRECTORY "${bitwuzla_build_dir}" MESSAGE
                     "Building Bitwuzla" COMMAND "${ninja_program}")
  # Meson may install into a different libdir than the old prebuilt. Remove its
  # archives and pkg-config files so discovery cannot select that copy.
  file(
    GLOB
    bitwuzla_old_files
    "${CAMADA_DEPS_INSTALL_DIR}/lib/libbitwuzla*.a"
    "${CAMADA_DEPS_INSTALL_DIR}/lib/*/libbitwuzla*.a"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/libbitwuzla*.a"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/*/libbitwuzla*.a"
    "${CAMADA_DEPS_INSTALL_DIR}/lib/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib/*/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/*/pkgconfig/bitwuzla.pc")
  if(bitwuzla_old_files)
    file(REMOVE ${bitwuzla_old_files})
  endif()
  camada_run_checked(
    WORKING_DIRECTORY
    "${bitwuzla_build_dir}"
    MESSAGE
    "Installing Bitwuzla"
    COMMAND
    "${ninja_program}"
    install)

  set(ENV{PKG_CONFIG_PATH} "${saved_pkg_config_path}")
endfunction()

# Always from source: the prebuilt archive bundles CaDiCaL under its own name,
# which would clash with the shared one in any build that also enables CVC5 or
# STP.
function(camada_setup_bitwuzla)
  # A tree staged before Bitwuzla had its own MPFR is rebuilt when downloads are
  # allowed, and so is one holding Bitwuzla before 0.10, the last to ship
  # libbitwuzlabv.a: the pkg-config file written below names 0.10's archives.
  camada_should_download_dependency(bitwuzla_download TRUE)
  file(GLOB bitwuzla_pre_0_10 "${CAMADA_DEPS_INSTALL_DIR}/lib*/libbitwuzlabv.a"
       "${CAMADA_DEPS_INSTALL_DIR}/lib*/*/libbitwuzlabv.a")
  # A tree staged before the FP_TO_IEEE_BV patch is rebuilt too.
  set(bitwuzla_enums "${CAMADA_DEPS_INSTALL_DIR}/include/bitwuzla/enums.h")
  set(bitwuzla_unpatched FALSE)
  if(EXISTS "${bitwuzla_enums}")
    file(STRINGS "${bitwuzla_enums}" bitwuzla_ieee_kind REGEX "FP_TO_IEEE_BV")
    if(NOT bitwuzla_ieee_kind)
      set(bitwuzla_unpatched TRUE)
    endif()
  endif()
  if(NOT EXISTS "${CAMADA_DEPS_INSTALL_DIR}/include/bitwuzla/c/bitwuzla.h"
     OR (bitwuzla_download AND bitwuzla_unpatched)
     OR (bitwuzla_download
         AND (bitwuzla_pre_0_10 OR NOT EXISTS
                                   "${CAMADA_DEPS_INSTALL_DIR}/lib/libmpfr.a")))
    camada_ensure_deps_dirs()
    camada_build_bitwuzla_from_source()
  endif()

  # GMP and MPFR are named the same way, and dropped from Requires: pkg-config
  # would otherwise resolve them itself, against whichever copies the system
  # provides, which are not necessarily the ones Bitwuzla was built against.
  camada_gmp_library(bitwuzla_gmp_lib)
  get_filename_component(bitwuzla_gmp_dir "${bitwuzla_gmp_lib}" DIRECTORY)
  set(bitwuzla_gmp_flags " -L${bitwuzla_gmp_dir} -lgmp")
  set(bitwuzla_requires "Requires: mpfr >= 4.2.1\n")
  if(EXISTS "${CAMADA_DEPS_INSTALL_DIR}/lib/libmpfr.a")
    set(bitwuzla_requires)
    set(bitwuzla_gmp_flags " -L${CAMADA_DEPS_INSTALL_DIR}/lib -lmpfr -lgmp")
  endif()

  file(
    GLOB
    bitwuzla_pc_files
    "${CAMADA_DEPS_INSTALL_DIR}/lib/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib/*/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/pkgconfig/bitwuzla.pc"
    "${CAMADA_DEPS_INSTALL_DIR}/lib64/*/pkgconfig/bitwuzla.pc")
  foreach(bitwuzla_pc_file IN LISTS bitwuzla_pc_files)
    get_filename_component(bitwuzla_pkgconfig_dir "${bitwuzla_pc_file}"
                           DIRECTORY)
    get_filename_component(bitwuzla_libdir "${bitwuzla_pkgconfig_dir}"
                           DIRECTORY)
    file(
      WRITE "${bitwuzla_pc_file}"
      "prefix=${CAMADA_DEPS_INSTALL_DIR}\nincludedir=\${prefix}/include\nlibdir=${bitwuzla_libdir}\n\nName: bitwuzla\nDescription: bitwuzla: bitwuzla\nVersion: ${CAMADA_BITWUZLA_GIT_TAG}\n${bitwuzla_requires}Libs: -L\${libdir} -lbitwuzla${bitwuzla_gmp_flags}\nCflags: -I\${includedir}\n"
    )
  endforeach()
endfunction()

# CVC5's prebuilt ships its own libcadical.a and its exported targets name it by
# bare name, so -lcadical resolves to the staged copy. Next to the shared
# CaDiCaL, that leaves two exported CaDiCaLs in one binary -- the arrangement
# this mechanism exists to prevent. Both are the same source built with the same
# flags, so point CVC5 at the shared archive and drop the redundant copy.
#
# Called from both paths through camada_setup_cvc5: a restored dependency cache
# returns before staging ever runs, and a tree cached before this fix still
# holds CVC5's copy. Idempotent, so running it on every configure is the point
# rather than a cost. CVC5 is built from source so it links the shared CaDiCaL
# instead of the copy its prebuilt archive ships. That removes the last consumer
# carrying its own, and with it the rewrite of CVC5's installed
# cvc5Targets.cmake that used to redirect a bare `cadical` link name onto the
# shared archive.
#
# Poly and SymFPU are fetched by CVC5's own --auto-download: Poly is enabled by
# default and the prebuilt shipped it, so leaving it on keeps CVC5's arithmetic
# unchanged. SymFPU is header-only and instantiated inside each consumer's own
# namespace, so it cannot collide the way CaDiCaL did.
function(camada_build_cvc5_from_source)
  # configure.sh is a POSIX shell script and the build wants a Unix make, so say
  # that plainly rather than failing later on a missing make, which names the
  # wrong cause. The prebuilt recipe had no Windows archive and refused here
  # too; the source build inherits that.
  if(WIN32)
    message(
      FATAL_ERROR
        "The CVC5 backend cannot be built on Windows; configure with -DCAMADA_SOLVER_CVC5_ENABLE=OFF."
    )
  endif()
  camada_find_program_with_prefixes(cvc5_make_program make)
  if(NOT cvc5_make_program)
    message(
      FATAL_ERROR
        "Building CVC5 from source needs make on PATH; install it or disable the CVC5 backend."
    )
  endif()

  camada_setup_shared_cadical()
  # CVC5 is linked against the shared GMP, so it has to be compiled against the
  # same headers. Its FindGMP searches the default paths and picks the system
  # gmp.h otherwise; the explicit cache entries skip that search.
  camada_gmp_library(cvc5_gmp_lib)
  set(cvc5_gmp_args)
  if(cvc5_gmp_lib STREQUAL "${CAMADA_DEPS_INSTALL_DIR}/lib/libgmp.a")
    set(cvc5_gmp_args
        -DGMP_INCLUDE_DIR=${CAMADA_DEPS_INSTALL_DIR}/include
        -DGMPXX_INCLUDE_DIR=${CAMADA_DEPS_INSTALL_DIR}/include
        -DGMP_LIBRARIES=${cvc5_gmp_lib}
        -DGMPXX_LIBRARIES=${CAMADA_DEPS_INSTALL_DIR}/lib/libgmpxx.a)
  endif()
  camada_fetch_git_source(cvc5src cvc5/cvc5 "${CAMADA_CVC5_GIT_TAG}"
                          cvc5_source_dir "${CAMADA_CVC5_SHA256}")
  set(cvc5_build_name camada)
  set(cvc5_build_dir "${cvc5_source_dir}/${cvc5_build_name}")
  file(REMOVE_RECURSE "${cvc5_build_dir}")

  # --dep-path, not -DCMAKE_PREFIX_PATH: configure.sh appends its own empty
  # -DCMAKE_PREFIX_PATH= after any the caller passes, which silently discards
  # it.
  camada_run_checked(
    WORKING_DIRECTORY
    "${cvc5_source_dir}"
    MESSAGE
    "Configuring CVC5 against the shared CaDiCaL"
    COMMAND
    ./configure.sh
    # 1.4.0 requires an explicit build type and dropped `production`;
    # `unrestricted` is documented as the equivalent, and matches what the
    # prebuilt archive was configured with.
    unrestricted
    --static
    --auto-download
    --name=${cvc5_build_name}
    --prefix=${CAMADA_DEPS_INSTALL_DIR}
    --dep-path=${CAMADA_CADICAL_PREFIX}
    # USE_PYTHON_VENV is left at CVC5's default (ON): it builds a venv under the
    # build tree and installs pyparsing there. Forcing it OFF makes CVC5
    # pip-install into the system interpreter, which PEP 668 refuses on Homebrew
    # and on recent Debian/Ubuntu ("externally-managed-environment").
    -DBUILD_BINDINGS_JAVA=OFF
    ${cvc5_gmp_args})

  # CVC5's configure generates Unix Makefiles, not Ninja. Bare `make -j` is
  # unbounded: make starts every ready target at once, and a few hundred
  # concurrent cc1plus instances exhaust a 16 GB CI runner long before the build
  # finishes (SIGTERM, ~85s in). Bound it by processor count.
  camada_job_count(cvc5_jobs)
  camada_run_checked(
    WORKING_DIRECTORY
    "${cvc5_build_dir}"
    MESSAGE
    "Building CVC5 with ${cvc5_jobs} job(s)"
    COMMAND
    "${cvc5_make_program}"
    -j${cvc5_jobs})
  camada_run_checked(
    WORKING_DIRECTORY
    "${cvc5_build_dir}"
    MESSAGE
    "Installing CVC5"
    COMMAND
    "${cvc5_make_program}"
    install)
endfunction()

# FORCE rebuilds an install that is already present, for a tree staged by an
# older recipe: its cvc5Config.cmake is valid, so the existence check alone
# would keep it and the CaDiCaL it was built against.
function(camada_setup_cvc5)
  set(cvc5_config "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cvc5/cvc5Config.cmake")
  if(EXISTS "${cvc5_config}" AND NOT "FORCE" IN_LIST ARGN)
    return()
  endif()

  camada_ensure_deps_dirs()
  camada_build_cvc5_from_source()

  # The prebuilt recipe staged CVC5's own CaDiCaL beside the library; a tree
  # migrating from it must not keep that second copy.
  file(REMOVE "${CAMADA_DEPS_INSTALL_DIR}/lib/libcadical.a")

  file(READ "${cvc5_config}" cvc5_config_contents)
  string(REPLACE "set(CVC5_BINDINGS_JAVA ON)" "set(CVC5_BINDINGS_JAVA OFF)"
                 cvc5_config_contents "${cvc5_config_contents}")
  file(WRITE "${cvc5_config}" "${cvc5_config_contents}")
endfunction()

# Populates one of STP's submodule directories from its own tarball. A tarball
# fetch brings no submodules, and STP add_subdirectory()s these, so the
# directory has to hold the real source rather than the empty placeholder the
# archive carries.
function(camada_place_stp_submodule destination package repository revision
         sha256)
  if(EXISTS "${destination}/CMakeLists.txt")
    return()
  endif()
  camada_fetch_git_source(${package} ${repository} ${revision} source_dir
                          ${sha256})
  file(REMOVE_RECURSE "${destination}")
  file(COPY "${source_dir}/" DESTINATION "${destination}")
endfunction()

function(camada_setup_stp)
  camada_setup_cryptominisat()
  set(stp_config "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/STP/STPConfig.cmake")
  # libabc-pic.a is staged by this function for STP >= 2.4.0 only, so its
  # presence also distinguishes a current install from a stale 2.3.x one left
  # behind in an existing build directory.
  if(EXISTS "${stp_config}" AND EXISTS
                                "${CAMADA_DEPS_INSTALL_DIR}/lib/libabc-pic.a")
    return()
  endif()

  message(
    STATUS
      "The STP 2.4.1 GitHub release asset is a standalone solver binary, not a development package with headers and libraries. Falling back to a source build for Camada's STP API wrapper."
  )

  camada_setup_minisat()
  camada_fetch_git_source(
    stpsrc stp/stp 2.4.1 stp_source_dir
    6f8bca3612e3d61868450dbf7771897b2a909f446e8de460bdf31f13a6cd0318)

  # STP keeps ABC and mimalloc as submodules and add_subdirectory()s both, but a
  # source tarball carries no submodules. Fetch each at the revision STP 2.4.1
  # pins, so the tree matches a checkout with `git submodule update --init`.
  camada_place_stp_submodule(
    "${stp_source_dir}/lib/extlib-abc" stpabc berkeley-abc/abc
    95393064368b7c05da4d6f0264fc3419c175c7cb
    b23f9384edb297a27cb0420d9f99ca4cf4e2a2a301ac10b41418f770a839cb9e)
  camada_place_stp_submodule(
    "${stp_source_dir}/lib/extlib-mimalloc" stpmimalloc microsoft/mimalloc
    30ac9d56b8b9ea57ae84bc8ef17ef39000da08fe
    c240b03282eab8d55a0348d4430c160bb8f73b1aff247dd45b7a10d03b2bdc9f)

  if(APPLE)
    # STATICCOMPILE implies BUILD_SHARED_LIBS=OFF, which makes STP link its
    # executables with -static; macOS has no static libc. STP offers no switch
    # for that flag alone, so remove its line -- and fail, rather than quietly
    # do nothing, if a newer STP words it differently.
    file(READ "${stp_source_dir}/CMakeLists.txt" stp_cmake_original)
    string(
      REPLACE
        "        set(CMAKE_EXE_LINKER_FLAGS \"\${CMAKE_EXE_LINKER_FLAGS} -static -Wl,--whole-archive -lpthread -Wl,--no-whole-archive -static \")"
        ""
        stp_cmake_contents
        "${stp_cmake_original}")
    if(stp_cmake_contents STREQUAL stp_cmake_original)
      message(
        FATAL_ERROR
          "STP's CMakeLists.txt no longer contains the -static executable linker flag this recipe removes on macOS. Update the patch in camada_setup_stp for this STP version."
      )
    endif()
    file(WRITE "${stp_source_dir}/CMakeLists.txt" "${stp_cmake_contents}")
  endif()

  set(stp_build_dir "${stp_source_dir}/build")
  set(cms_config_dir "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/cryptominisat5")
  camada_find_program_with_prefixes(stp_bison_executable bison)
  camada_find_program_with_prefixes(stp_flex_executable flex)
  file(REMOVE_RECURSE "${stp_build_dir}")
  file(MAKE_DIRECTORY "${stp_build_dir}")

  set(_camada_stp_cmake_args
      ..
      -GNinja
      -DONLY_SIMPLE=ON
      -DCMAKE_INSTALL_PREFIX=${CAMADA_DEPS_INSTALL_DIR}
      -DCMAKE_BUILD_TYPE=Release
      -DCMAKE_CXX_FLAGS=-DABC_USE_STDINT_H=1
      # The stp binary doubles as an SMT-LIB pipeline child in the regression
      # suite.
      -DBUILD_EXECUTABLES=ON
      -DSTATICCOMPILE=ON
      -DBUILD_SHARED_LIBS=OFF
      -Dminisat_DIR=${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/minisat
      # STP's Findminisat.cmake module ignores minisat_DIR; without these hints
      # it can resolve a system minisat whose headers and ABI differ from the
      # staged one.
      -DMINISAT_INCLUDE_DIRS=${CAMADA_DEPS_INSTALL_DIR}/include
      -DMINISAT_LIBDIR=${CAMADA_DEPS_INSTALL_DIR}/lib
      -Dcryptominisat5_DIR=${cms_config_dir})
  if(APPLE)
    list(APPEND _camada_stp_cmake_args -DHAVE_UNISTD_H=ON)
  endif()
  if(stp_bison_executable)
    list(APPEND _camada_stp_cmake_args
         -DBISON_EXECUTABLE=${stp_bison_executable})
  endif()
  if(stp_flex_executable)
    list(APPEND _camada_stp_cmake_args -DFLEX_EXECUTABLE=${stp_flex_executable})
  endif()
  camada_run_checked(
    WORKING_DIRECTORY
    "${stp_build_dir}"
    MESSAGE
    "Configuring STP"
    COMMAND
    ${CMAKE_COMMAND}
    ${_camada_stp_cmake_args})
  camada_run_checked(WORKING_DIRECTORY "${stp_build_dir}" MESSAGE
                     "Building STP" COMMAND ninja)
  camada_run_checked(
    WORKING_DIRECTORY
    "${stp_build_dir}"
    MESSAGE
    "Installing STP"
    COMMAND
    ninja
    install)

  # STP >= 2.4.0 builds ABC as a separate static archive that its exported
  # target references from the build tree but never installs; stage it next to
  # libstp.a so FindSTP.cmake can link it.
  file(COPY "${stp_build_dir}/lib/libabc-pic.a"
       DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/lib")
endfunction()

function(camada_setup_yices)
  set(yices_lib "${CAMADA_DEPS_INSTALL_DIR}/lib/libyices.a")
  set(yices_header "${CAMADA_DEPS_INSTALL_DIR}/include/yices.h")
  set(yices_shared_lib "${CAMADA_DEPS_INSTALL_DIR}/lib/libyices.so")
  set(yices_shared_soname "${CAMADA_DEPS_INSTALL_DIR}/lib/libyices.so.2.8.0")
  if(BUILD_SHARED_LIBS
     AND EXISTS "${yices_shared_lib}"
     AND EXISTS "${yices_header}")
    return()
  endif()
  if(NOT BUILD_SHARED_LIBS
     AND EXISTS "${yices_lib}"
     AND EXISTS "${yices_header}")
    if(EXISTS "${yices_shared_soname}" AND NOT EXISTS "${yices_shared_lib}")
      file(CREATE_LINK "${yices_shared_soname}" "${yices_shared_lib}" SYMBOLIC)
    endif()
    return()
  endif()

  camada_ensure_deps_dirs()
  if(NOT BUILD_SHARED_LIBS)
    message(
      STATUS
        "Using a Yices source build for static Camada builds because the upstream prebuilt archive does not provide complete link dependency metadata."
    )
  else()
    message(
      STATUS
        "Using a Yices source build because Camada requires a Yices library with complete transitive dependencies."
    )
  endif()

  # Yices links GMP statically and is told exactly which archive to use, so it
  # follows the build-wide choice rather than assuming a staged copy.
  camada_gmp_library(yices_gmp_lib)
  get_filename_component(yices_gmp_lib_dir "${yices_gmp_lib}" DIRECTORY)
  set(yices_gmp_include_dir "${CAMADA_DEPS_INSTALL_DIR}/include")
  # Yices absorbs GMP statically, so its shared library would export GMP as well
  # as its own API, competing with every other provider in the process. Its link
  # honours LDFLAGS, so the export list goes in there rather than patching its
  # makefile.
  camada_exported_symbols_flag(yices_exports_flag
                               "${CMAKE_CURRENT_LIST_DIR}/yices.exports")
  set(yices_ldflags "-L${yices_gmp_lib_dir} ${yices_exports_flag}")
  camada_fetch_git_source(
    yicessrc SRI-CSL/yices2 yices-2.8.0 yices_source_dir
    cb4c58c3508a5e67c156ba26182cd540af644fb7ba39b2873feebf73f21201b2)
  camada_run_checked(WORKING_DIRECTORY "${yices_source_dir}" MESSAGE
                     "Preparing Yices" COMMAND autoreconf)
  # Thread safety lets separate solvers run on separate threads: Yices locks its
  # process-wide term tables. 2.7.0's version deadlocked in assumption checks
  # (SRI-CSL/yices2#609), hence the 2.8.0 minimum.
  camada_run_checked(
    WORKING_DIRECTORY
    "${yices_source_dir}"
    MESSAGE
    "Configuring Yices"
    COMMAND
    ./configure
    --prefix
    ${CAMADA_DEPS_INSTALL_DIR}
    --with-static-gmp=${yices_gmp_lib}
    --enable-thread-safety
    CPPFLAGS=-I${yices_gmp_include_dir}
    LDFLAGS=${yices_ldflags})
  camada_run_checked(
    WORKING_DIRECTORY
    "${yices_source_dir}"
    MESSAGE
    "Building Yices"
    COMMAND
    make
    -j)
  camada_run_checked(
    WORKING_DIRECTORY
    "${yices_source_dir}"
    MESSAGE
    "Building Yices static library"
    COMMAND
    make
    static-lib)
  camada_run_checked(
    WORKING_DIRECTORY
    "${yices_source_dir}"
    MESSAGE
    "Installing Yices"
    COMMAND
    make
    install)
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/yices")
endfunction()

# Z3's own CMake build, in the variant Camada is built as. A static Z3 is
# position-independent so it can land in a shared library. Z3 vendors no SAT
# engine of its own to clash with the shared CaDiCaL, and uses its internal
# multiprecision rather than GMP, so it adds nothing to the single-GMP story.
# The z3 executable is built only with the regression suite, whose SMT-LIB
# pipeline tests drive it.
#
# Each variant keeps its build tree, configured --fresh so the initial cache
# below always applies: a rebuild (a variant switch, the regression suite turned
# on, a retried install) recompiles only what changed. A CMake-built dependency
# gets Camada's own toolchain and flags (so a release build's path remapping and
# macOS deployment target reach it) through an initial-cache file: a ';' in -D
# arguments splits them in camada_run_checked.
function(camada_write_initial_cache path)
  file(WRITE "${path}" "")
  foreach(inherited IN ITEMS C_COMPILER CXX_COMPILER C_FLAGS CXX_FLAGS
                             OSX_DEPLOYMENT_TARGET OSX_ARCHITECTURES)
    if(CMAKE_${inherited})
      file(APPEND "${path}"
           "set(CMAKE_${inherited} [==[${CMAKE_${inherited}}]==] "
           "CACHE STRING \"\" FORCE)\n")
    endif()
  endforeach()
endfunction()

function(camada_build_z3_from_source)
  camada_fetch_git_source(z3src Z3Prover/z3 "${CAMADA_Z3_GIT_TAG}"
                          z3_source_dir "${CAMADA_Z3_SHA256}")
  if(BUILD_SHARED_LIBS)
    set(z3_shared ON)
    set(z3_build_dir "${z3_source_dir}/camada-build-shared")
  else()
    set(z3_shared OFF)
    set(z3_build_dir "${z3_source_dir}/camada-build-static")
  endif()
  if(CAMADA_ENABLE_REGRESSION)
    set(z3_executable ON)
  else()
    set(z3_executable OFF)
  endif()
  if(APPLE)
    set(z3_rpath "@loader_path/../lib")
  else()
    set(z3_rpath "\$ORIGIN/../lib")
  endif()

  set(z3_cmake_args
      -DCMAKE_BUILD_TYPE=${CAMADA_Z3_BUILD_TYPE}
      -DCMAKE_INSTALL_PREFIX=${CAMADA_DEPS_INSTALL_DIR}
      # Z3's default libdir would otherwise follow the host's lib64 convention.
      -DCMAKE_INSTALL_LIBDIR=lib
      -DBUILD_SHARED_LIBS=${z3_shared}
      -DCMAKE_POSITION_INDEPENDENT_CODE=ON
      # The z3 executable has to find a shared libz3 beside the install.
      "-DCMAKE_INSTALL_RPATH=${z3_rpath}"
      -DZ3_BUILD_EXECUTABLE=${z3_executable}
      -DZ3_BUILD_TEST_EXECUTABLES=OFF
      -DZ3_ENABLE_EXAMPLE_TARGETS=OFF
      # A tarball carries no git history to describe.
      -DZ3_INCLUDE_GIT_HASH=OFF
      -DZ3_INCLUDE_GIT_DESCRIBE=OFF)
  camada_write_initial_cache("${z3_source_dir}/camada-initial-cache.cmake")
  list(APPEND z3_cmake_args -C "${z3_source_dir}/camada-initial-cache.cmake")

  # Ninja when it is there (the Bitwuzla recipe needs it anyway): a Unix
  # Makefiles tree built with a wide -j once lost object directories under the
  # build mid-way, the signature of a regeneration racing the compile jobs,
  # while Ninja regenerates as a single prerequisite step.
  camada_find_program_with_prefixes(z3_ninja_program ninja)
  if(z3_ninja_program)
    set(z3_generator Ninja)
  else()
    set(z3_generator "${CMAKE_GENERATOR}")
  endif()

  camada_run_checked(
    WORKING_DIRECTORY
    "${z3_source_dir}"
    MESSAGE
    "Configuring Z3"
    COMMAND
    "${CMAKE_COMMAND}"
    --fresh
    -S
    "${z3_source_dir}"
    -B
    "${z3_build_dir}"
    -G
    "${z3_generator}"
    ${z3_cmake_args})

  camada_job_count(z3_jobs)
  camada_run_checked(
    WORKING_DIRECTORY
    "${z3_source_dir}"
    MESSAGE
    "Building Z3 with ${z3_jobs} job(s)"
    COMMAND
    "${CMAKE_COMMAND}"
    --build
    "${z3_build_dir}"
    --parallel
    ${z3_jobs})
  camada_run_checked(
    WORKING_DIRECTORY
    "${z3_source_dir}"
    MESSAGE
    "Installing Z3"
    COMMAND
    "${CMAKE_COMMAND}"
    --install
    "${z3_build_dir}")

  # A tree migrating from the prebuilt recipe still holds its shared and static
  # libraries under bin/, its Python copy, and its shared-package CMake
  # metadata; none of it matches the static install above.
  file(GLOB z3_prebuilt_leftovers "${CAMADA_DEPS_INSTALL_DIR}/bin/libz3*")
  file(REMOVE ${z3_prebuilt_leftovers})
  file(REMOVE_RECURSE "${CAMADA_DEPS_INSTALL_DIR}/bin/python")
endfunction()

function(camada_setup_z3)
  if(NOT WIN32)
    # The source build installs under lib/; the prebuilt recipe staged both
    # variants under bin/, so a tree migrating from it has z3.h but nothing here
    # and rebuilds. Both variants can sit side by side in one prefix.
    if(BUILD_SHARED_LIBS)
      set(z3_installed "lib/libz3${CMAKE_SHARED_LIBRARY_SUFFIX}")
    else()
      set(z3_installed "lib/libz3.a")
    endif()
    if(EXISTS "${CAMADA_DEPS_INSTALL_DIR}/${z3_installed}"
       AND (NOT CAMADA_ENABLE_REGRESSION OR EXISTS
                                            "${CAMADA_DEPS_INSTALL_DIR}/bin/z3"
           ))
      return()
    endif()
    camada_ensure_deps_dirs()
    camada_build_z3_from_source()
    return()
  endif()

  set(z3_lib "${CAMADA_DEPS_INSTALL_DIR}/lib/libz3.a")
  if(BUILD_SHARED_LIBS)
    set(z3_lib
        "${CAMADA_DEPS_INSTALL_DIR}/bin/libz3${CMAKE_SHARED_LIBRARY_SUFFIX}")
  endif()
  if(EXISTS "${z3_lib}" OR EXISTS "${CAMADA_DEPS_INSTALL_DIR}/include/z3.h")
    return()
  endif()

  camada_ensure_deps_dirs()
  camada_select_prebuilt_url(z3_url Z3)

  get_filename_component(z3_archive_name "${z3_url}" NAME)
  string(REGEX REPLACE "\\.zip$" "" z3_root_dir_name "${z3_archive_name}")
  set(z3_archive "${CAMADA_DEPS_SRC_DIR}/${z3_archive_name}")
  set(z3_root_dir "${CAMADA_DEPS_SRC_DIR}/${z3_root_dir_name}")

  camada_download_file("${z3_url}" "${z3_archive}")
  camada_extract_archive(
    ARCHIVE_PATH
    "${z3_archive}"
    DESTINATION_DIR
    "${CAMADA_DEPS_SRC_DIR}"
    MARKER_PATH
    "${z3_root_dir}"
    ARCHIVE_URL
    "${z3_url}"
    SOURCE_DIR
    "${z3_root_dir}")
  camada_stage_prebuilt_tree("${z3_root_dir}")
endfunction()

# Stage the macOS MathSAT binary into ${CAMADA_DEPS_INSTALL_DIR}/bin and rewrite
# its hard-coded /opt/local/lib/libgmp.10.dylib LC_LOAD_DYLIB so the binary can
# launch on machines that don't ship MacPorts. The vendor archive's prebuilt
# binary always points at the MacPorts GMP path; on Homebrew hosts dyld aborts
# the process before it reads any input, which breaks every SMTLIB pipeline test
# for MathSAT. We rewrite the path to whichever libgmp.10.dylib we can locate
# (Homebrew first, then a few well-known prefixes) and ad-hoc resign because
# arm64 rejects a modified binary that still carries its old signature. If no
# usable dylib is found we leave the binary alone — a MacPorts host already
# satisfies the original load path, and any other host will have its pipeline
# tests SKIP because the binary will fail to launch.
function(camada_stage_macos_mathsat_binary mathsat_source_dir)
  set(src_binary "${mathsat_source_dir}/bin/mathsat")
  if(NOT EXISTS "${src_binary}")
    return()
  endif()

  set(dst_binary "${CAMADA_DEPS_INSTALL_DIR}/bin/mathsat")
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/bin")
  file(COPY "${src_binary}" DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/bin")

  set(_gmp_candidates "")
  find_program(_camada_brew brew)
  if(_camada_brew)
    execute_process(
      COMMAND "${_camada_brew}" --prefix gmp
      OUTPUT_VARIABLE _brew_gmp_prefix
      OUTPUT_STRIP_TRAILING_WHITESPACE
      RESULT_VARIABLE _brew_gmp_rc
      ERROR_QUIET)
    if(_brew_gmp_rc EQUAL 0 AND _brew_gmp_prefix)
      list(APPEND _gmp_candidates "${_brew_gmp_prefix}/lib/libgmp.10.dylib")
    endif()
  endif()
  list(
    APPEND
    _gmp_candidates
    "/opt/homebrew/opt/gmp/lib/libgmp.10.dylib"
    "/opt/homebrew/lib/libgmp.10.dylib"
    "/usr/local/opt/gmp/lib/libgmp.10.dylib"
    "/usr/local/lib/libgmp.10.dylib"
    "/opt/local/lib/libgmp.10.dylib")

  set(_gmp_dylib "")
  foreach(candidate IN LISTS _gmp_candidates)
    if(EXISTS "${candidate}")
      set(_gmp_dylib "${candidate}")
      break()
    endif()
  endforeach()

  if(NOT _gmp_dylib)
    message(
      STATUS
        "MathSAT: no libgmp.10.dylib found on host; SMTLIB pipeline tests will SKIP."
    )
    return()
  endif()

  if(_gmp_dylib STREQUAL "/opt/local/lib/libgmp.10.dylib")
    return()
  endif()

  execute_process(
    COMMAND install_name_tool -change /opt/local/lib/libgmp.10.dylib
            "${_gmp_dylib}" "${dst_binary}" RESULT_VARIABLE _rc)
  if(NOT _rc EQUAL 0)
    message(
      WARNING "MathSAT: install_name_tool failed (${_rc}) on ${dst_binary}")
    return()
  endif()
  execute_process(COMMAND codesign --force --sign - "${dst_binary}"
                  RESULT_VARIABLE _rc)
  if(NOT _rc EQUAL 0)
    message(WARNING "MathSAT: codesign failed (${_rc}) on ${dst_binary}")
  endif()
endfunction()

function(camada_setup_mathsat)
  set(mathsat_header "${CAMADA_DEPS_INSTALL_DIR}/include/mathsat.h")
  if(EXISTS "${mathsat_header}")
    if(CMAKE_HOST_SYSTEM_NAME MATCHES "Darwin")
      camada_select_mathsat_prebuilt_info(_unused_url _unused_archive
                                          _cached_source_dir)
      camada_stage_macos_mathsat_binary("${_cached_source_dir}")
    endif()
    return()
  endif()

  camada_setup_gmp()
  camada_ensure_deps_dirs()
  camada_select_mathsat_prebuilt_info(mathsat_url mathsat_archive
                                      mathsat_source_dir)

  camada_try_download_file("${mathsat_url}" "${mathsat_archive}"
                           mathsat_download_succeeded)
  if(NOT mathsat_download_succeeded)
    message(
      WARNING
        "Skipping MathSAT download because the vendor archive is currently unavailable."
    )
    return()
  endif()
  camada_extract_archive(
    ARCHIVE_PATH
    "${mathsat_archive}"
    DESTINATION_DIR
    "${CAMADA_DEPS_SRC_DIR}"
    MARKER_PATH
    "${mathsat_source_dir}/include/mathsat.h"
    ARCHIVE_URL
    "${mathsat_url}"
    SOURCE_DIR
    "${mathsat_source_dir}")

  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/lib")
  file(MAKE_DIRECTORY "${CAMADA_DEPS_INSTALL_DIR}/include")

  if(CMAKE_HOST_SYSTEM_NAME MATCHES "Darwin")
    file(COPY "${mathsat_source_dir}/lib"
         DESTINATION "${CAMADA_DEPS_INSTALL_DIR}")
    file(COPY "${mathsat_source_dir}/include"
         DESTINATION "${CAMADA_DEPS_INSTALL_DIR}")
    if(EXISTS "/usr/local/include/gmp.h"
       AND NOT EXISTS "${CAMADA_DEPS_INSTALL_DIR}/include/gmp.h")
      execute_process(
        COMMAND ${CMAKE_COMMAND} -E create_symlink /usr/local/include/gmp.h
                "${CAMADA_DEPS_INSTALL_DIR}/include/gmp.h")
    endif()
    camada_stage_macos_mathsat_binary("${mathsat_source_dir}")
  else()
    file(COPY "${mathsat_source_dir}/lib/"
         DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/lib")
    file(COPY "${mathsat_source_dir}/include/"
         DESTINATION "${CAMADA_DEPS_INSTALL_DIR}/include")
  endif()
endfunction()

function(camada_setup_catch2)
  if(EXISTS "${CAMADA_DEPS_INSTALL_DIR}/lib/cmake/Catch2/Catch2Config.cmake")
    return()
  endif()
  message(STATUS "Catch2 not found locally. Building it for regression.")
  camada_ensure_deps_dirs()
  camada_fetch_git_source(catch2src catchorg/Catch2 "${CAMADA_CATCH2_GIT_TAG}"
                          catch2_source_dir "${CAMADA_CATCH2_SHA256}")
  set(catch2_build_dir "${catch2_source_dir}/camada-build")
  camada_write_initial_cache("${catch2_source_dir}/camada-initial-cache.cmake")
  if(CMAKE_BUILD_TYPE)
    set(catch2_build_type "${CMAKE_BUILD_TYPE}")
  else()
    set(catch2_build_type Release)
  endif()
  camada_run_checked(
    WORKING_DIRECTORY
    "${catch2_source_dir}"
    MESSAGE
    "Configuring Catch2"
    COMMAND
    "${CMAKE_COMMAND}"
    --fresh
    -S
    "${catch2_source_dir}"
    -B
    "${catch2_build_dir}"
    -G
    "${CMAKE_GENERATOR}"
    -C
    "${catch2_source_dir}/camada-initial-cache.cmake"
    -DCMAKE_BUILD_TYPE=${catch2_build_type}
    -DCMAKE_INSTALL_PREFIX=${CAMADA_DEPS_INSTALL_DIR}
    -DCMAKE_INSTALL_LIBDIR=lib
    -DBUILD_TESTING=OFF
    -DCATCH_INSTALL_DOCS=OFF
    -DCATCH_INSTALL_EXTRAS=ON)
  camada_job_count(catch2_jobs)
  camada_run_checked(
    WORKING_DIRECTORY
    "${catch2_source_dir}"
    MESSAGE
    "Building Catch2 with ${catch2_jobs} job(s)"
    COMMAND
    "${CMAKE_COMMAND}"
    --build
    "${catch2_build_dir}"
    --config
    ${catch2_build_type}
    --parallel
    ${catch2_jobs})
  camada_run_checked(
    WORKING_DIRECTORY
    "${catch2_source_dir}"
    MESSAGE
    "Installing Catch2"
    COMMAND
    "${CMAKE_COMMAND}"
    --install
    "${catch2_build_dir}"
    --config
    ${catch2_build_type})
endfunction()
