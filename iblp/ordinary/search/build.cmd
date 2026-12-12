@echo off
setlocal
set "target="
if /I "%~1"=="universe" set "target=universe"
if /I "%~1"=="exact" set "target=exact"
if /I "%~1"=="literal" set "target=literal"
if not defined target (
    echo Usage: build.cmd exact  or  build.cmd universe  or  build.cmd literal
    exit /b 1
)
where cl >nul 2>nul || (
    echo Run this script from the x64 Native Tools Command Prompt for Visual Studio.
    exit /b 1
)
cl /nologo /std:c++20 /O2 /arch:AVX2 /EHsc /utf-8 /cgthreads1 /Fe:%target%.exe %target%.cpp /link /CGTHREADS:1 /STACK:16777216
exit /b %errorlevel%
