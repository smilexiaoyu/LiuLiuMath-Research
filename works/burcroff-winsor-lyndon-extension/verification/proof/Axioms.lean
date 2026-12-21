import BurcroffWinsor

set_option pp.universes true in
#check Papers.BurcroffWinsor.extension

universe u

example : InfiniteWord.BurcroffWinsorConjecture.{u} :=
  Papers.BurcroffWinsor.extension.{u}

#print axioms Papers.BurcroffWinsor.extension
