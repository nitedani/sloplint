import colors from 'picocolors'
import { z } from 'zod'
// ^ undeclared-package-dependency
import chalk from 'chalk'
// ^ undeclared-package-dependency

export const schema = z.string()
export const paint = (text: string): string => chalk.red(colors.bold(text))
