module
public import Resonant.Compression.Regular

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
def atom (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (t : ℝ) :=
  shape v d χ h y t / (Real.sqrt (jac d y t) * Real.sqrt (amount v d χ h y))

lemma atom_reg (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) (ht : t ∈ window d) :
    ContDiffAt ℝ 2 (fun p : E N × ℝ => atom v d χ h p.1 p.2) (y,t) := by
  obtain ⟨T⟩ := collar hd
  have hp := amount_pos hv hd hc hh hy
  have hj := Tube.jac_pos hd T hy (short T ht)
  exact ((shape_reg hv hd hc hy h t).of_le (by simp)).div
    (((jac_reg hd hy t).sqrt hj.ne').mul
      ((((amount_reg hv hd hc hy h).sqrt hp.ne').of_le (by simp)).comp (f := Prod.fst)
        (y,t) contDiffAt_fst)) (mul_pos (Real.sqrt_pos.mpr hj) (Real.sqrt_pos.mpr hp)).ne'

lemma atom_zero (ht : χ t = 0) : atom v d χ h y t = 0 := by
  simp [atom,shape,ht]

lemma unit (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) :
    (∫ t in window d, jac d y t * atom v d χ h y t ^ 2) = 1 := by
  obtain ⟨T⟩ := collar hd
  have hp := amount_pos hv hd hc hh hy
  have he : (∫ t in window d, jac d y t * atom v d χ h y t ^ 2) =
      ∫ t in window d, shape v d χ h y t ^ 2 / amount v d χ h y := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hj := Tube.jac_pos hd T hy (short T ht)
    dsimp only [atom]
    rw [div_pow,mul_pow,Real.sq_sqrt hj.le,Real.sq_sqrt hp.le]
    field_simp
  rw [he,integral_div]
  exact div_self hp.ne'

lemma extract (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) (ψ : Field N) :
    (∫ t in window d, jac d y t * atom v d χ h y t * ψ (d.atR y t)) =
      compressed v d χ h ψ y := by
  obtain ⟨T⟩ := collar hd
  have hp := Real.sqrt_pos.mpr (amount_pos hv hd hc hh hy)
  rw [compressed_eq hc hh,coeff,← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hj := Tube.jac_pos hd T hy (short T ht)
  have hs := Real.sqrt_pos.mpr hj
  dsimp only [atom]
  field_simp
  rw [Real.sq_sqrt hj.le]
  ring


end Corner.Compression
