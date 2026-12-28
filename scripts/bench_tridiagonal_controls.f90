! Interface-only witnesses for the unpublished C benchmark. Compile separately
! without LTO so every call crosses the same Fortran ABI as the comparator.
subroutine dgttrf(n, dl, d, du, du2, ipiv, info)
    implicit none
    integer :: n, ipiv(*), info
    double precision :: dl(*), d(*), du(*), du2(*)
    info = 0
end subroutine

subroutine dgttrs(trans, n, nrhs, dl, d, du, du2, ipiv, b, ldb, info)
    implicit none
    character :: trans
    integer :: n, nrhs, ipiv(*), ldb, info
    double precision :: dl(*), d(*), du(*), du2(*), b(ldb, *)
    info = 0
end subroutine
