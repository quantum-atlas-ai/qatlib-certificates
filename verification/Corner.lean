module

import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner

open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
open scoped ComplexOrder

set_option autoImplicit false
set_option warningAsError true

example : (cornerGram - cornerMetric).PosSemidef := cornerGram_sandwich.1

example : ((34 : ℝ) • cornerMetric - cornerGram).PosSemidef := cornerGram_sandwich.2

#print axioms cornerGram_sandwich
