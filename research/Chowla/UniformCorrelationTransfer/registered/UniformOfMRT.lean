import MRTBridge
import PublicFourier

/-! Apply the accepted Fourier estimate (@justusklocke-cloud, #32210) and
the uniform transference of @jared-jasinski (#9867) to the exact corrected
Matomäki–Radziwiłł–Tao Theorem 1.3 interface formalized in OpenAI/math. -/
namespace ChowlaMRTBridge

theorem uniform_of_MRT (mrt : OAI.TwoPointCorrelations.MRTLiouvilleShortInput) :
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform :=
  OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1.main
    (local_energy_of_MRT mrt) OMA.solution

end ChowlaMRTBridge

#print axioms ChowlaMRTBridge.uniform_of_MRT
