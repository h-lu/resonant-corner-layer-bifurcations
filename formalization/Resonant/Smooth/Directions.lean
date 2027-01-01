module
public import Resonant.Smooth.Lift

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma tangent_fields (hd : Geometry d) (hx : x ∈ d.closed) (n : ℕ) :
    ∃ e : E N, ‖e‖ = 1 ∧ ∀ v : E N, height e v = 0 →
      ∃ F : E N → E N, ContDiff ℝ (n+3:ℕ) F ∧ F x = v ∧
        ∀ g, ClassicalField d g → Neumann d (act F g) := by
  by_cases ho : x ∈ d.Ω
  · let i : Fin N := ⟨0,hd.nontrivialDim⟩
    refine ⟨standard i,by simp [standard],fun v _ => ?_⟩
    obtain ⟨b,hb,h₁,h₂⟩ := localize (hd.isOpen.eventually_mem ho)
    let F := fun y => b y • v
    refine ⟨F,(hb.of_le (by simp)).smul contDiff_const,by simp [F,h₁.eq_of_nhds],
      fun g _ y hy w _ => ?_⟩
    have ht : y ∉ tsupport b := fun h => (hd.isOpen.frontier_eq ▸ hy).2 (h₂ _ h)
    have he : act F g =ᶠ[𝓝 y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
      simp [act,F,hz]
    simp [he.fderiv_eq]
  have ht : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hx,ho⟩
  obtain ⟨e,h⟩ := hd.domain.2.2.2 x ht
  obtain ⟨q,hq,hz,hn,hs,rfl⟩ := h
  refine ⟨‖gradient q x‖⁻¹ • gradient q x,?_,fun v hv => lift hd ht hq hn hs ?_ n⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [height_eq,real_inner_smul_left,inner_gradient_left] at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))

end Corner.Up

