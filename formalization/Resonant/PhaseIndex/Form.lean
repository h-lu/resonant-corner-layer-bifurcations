module
public import Resonant.DilateField.Radius
public import Resonant.Virial.Multiplier

@[expose] public noncomputable section
namespace Corner.PhaseIndex
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Module Reduce
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {L : E m →L[ℝ] E m} {M : E n →L[ℝ] E n} {q i : ℕ}

abbrev Sym (J : E k →L[ℝ] E k) := LinearMap.IsSymmetric J.toLinearMap
def index (hs : Sym J) := (Negative.indices hs).ncard
def nullity (J : E k →L[ℝ] E k) := finrank ℝ (LinearMap.ker J.toLinearMap)

lemma inertia (hs : Sym J) : FiniteInertia J (index hs) (nullity J) :=
  ⟨hs,Negative.dim k,rfl,rfl⟩

lemma get (h : FiniteInertia J n m) :
    ∃ hs : Sym J, index hs = n ∧ nullity J = m := by
  obtain ⟨hs,_,hn,hm⟩ := h
  exact ⟨hs,hn,hm⟩

lemma hessian (hf : ContDiffAt ℝ ∞ Φ x) : Sym (fderiv ℝ (gradient Φ) x) := by
  intro y z
  have ht : ContDiffAt ℝ 2 Φ x := hf.of_le (by simp)
  change ⟪fderiv ℝ (gradient Φ) x y,z⟫ = ⟪y,fderiv ℝ (gradient Φ) x z⟫
  rw [real_inner_comm _ y,Virial.hess_grad ht,Virial.hess_grad ht]
  exact ht.isSymmSndFDerivAt (by simp) y z

lemma symmetric (h : Potential Φ F r) (hx : ‖x‖ < r) : Sym (fderiv ℝ F x) := by
  have he : F =ᶠ[𝓝 x] gradient Φ :=
    (continuousAt_id.norm.eventually (gt_mem_nhds hx)).mono fun _ hy => (h.grad _ hy.le).symm
  rw [he.fderiv_eq]
  exact hessian (h.smooth x hx.le)

omit [FiniteDimensional ℝ V] in
lemma lower (hs : Sym J) (D : V →ₗ[ℝ] E k)
    (hn : ∀ z, z ≠ 0 → ⟪J (D z),D z⟫ < 0) :
    finrank ℝ V ≤ index hs := by
  have hi : Function.Injective ((Negative.read hs).comp D) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => by_contra fun he =>
      (hn y he).not_ge (Negative.nonnegative hs (D y) hy)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq (Negative.rank hs)

lemma upper (hs : Sym J) (D : E k →ₗ[ℝ] V)
    (hp : ∀ z, D z = 0 → 0 ≤ ⟪J z,z⟫) :
    index hs ≤ finrank ℝ V := by
  have hi : Function.Injective (D.comp (Negative.write hs)) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => by_contra fun he =>
      (Negative.negative hs he).not_ge (hp _ hy)
  exact (Negative.rank hs).symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)

end Corner.PhaseIndex
