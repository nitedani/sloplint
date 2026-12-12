const pages = import.meta.glob('./pages/*.ts')
// ^ unsafe-any-leak unsafe-any-leak
console.log(pages)
// ^ console-log
