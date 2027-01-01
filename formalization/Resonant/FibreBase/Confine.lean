module
public import Resonant.FibreBase.Fixed
public import Resonant.LogTail.Mode

@[expose] public noncomputable section
namespace Corner.FibreBase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}

lemma stable (β : Weight B) (hv : Calibrated v) (hD : Label B.d D) (hu : Reference v B.d D U)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ B.d.closed, |U h x - V h x| ≤ h^2) :
    ∃ L, LogTail.Safe β V D L := by
  obtain ⟨a,ha,A,hA,ht⟩ := Locality.confine B.ok hv hD hu
  let L := a/2/(‖β.density‖+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L,hl,a/2,half_pos ha,A,hA,(mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hl.le).trans_eq (div_mul_cancel₀ _ (by positivity)),?_⟩
  filter_upwards [ht,hc,Ioo_mem_nhdsGT ha] with h ht' hc' hh x hx hz
  apply ht' x hx
  rw [Z,div_le_iff₀ hh.1] at hz ⊢
  nlinarith [le_trans (le_abs_self _) (hc' x hx),mul_le_mul_of_nonneg_right hh.2.le hh.1.le]

lemma safe (hv : Calibrated v) (hd : Geometry δ) (hp : HalfSpace δ) (hj : 1 ≤ j)
    (ha : Geometry (rotated δ j r)) (hD : Label δ Γ)
    (hu : Reference v (rotated δ j r) (quotient (k+1) j ⁻¹' Γ) Y)
    (β : Weight (domain ha)) :
    ∃ L, LogTail.Safe β (sectionRef k j Y) (quotient (k+1) j ⁻¹' Γ) L := by
  apply stable β hv (Rotation.preimage_label hp hj hD r) hu
  filter_upwards [fibre hv hd hp hj ha hD hu 2] with h he x hx
  rw [← Real.rpow_ofNat]
  specialize he x hx (sectionMap k j x)
  change x ∈ (rotated δ j r).closed at hx
  rw [Rotation.closed hp] at hx
  exact he (Rotation.section_eq (Rotation.pole_norm j) (hp _ hx).le).symm

lemma invPow (R : Regime ι) (m : ℕ) : Cost R false (fun i => (R.h i ^ m)⁻¹) := by
  apply (Cost.power R (-(m:ℝ))).congr
  filter_upwards [R.pos] with i hi
  rw [Real.rpow_neg hi.le,Real.rpow_natCast]

lemma Prepared.potential (H : Prepared G U R) (n : ℕ) :
    Away.Jets R false n (fun i => pot (R.h i ^ 3) (ref B U (R.h i))) := by
  have hm : Away.Jets R false n (fun _ => mean B) := by
    apply (Away.Jets.smooth (B := B) R n B.ok.mean_smooth).congr
    filter_upwards with i
    rfl
  apply ((H.growth n).sub hm).smul
  simp only [div_eq_mul_inv]
  exact (Cost.const R (2:ℝ)).mul (invPow R 3)

end Corner.FibreBase
