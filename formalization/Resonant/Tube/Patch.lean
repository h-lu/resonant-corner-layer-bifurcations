module
public import Resonant.Tube.Straight

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}
open RefBuild
variable {Ψ : E N → E n} {W : Set (E n)}

structure Patch (d : Data N) (Φ : E n → E N) (Ψ : E N → E n) (W : Set (E n)) : Prop where
  compact : IsCompact W
  reg : ∀ ξ ∈ W, ContDiffAt ℝ 1 Φ ξ
  surface : ∀ ξ ∈ W, OnSurface d Φ ξ
  inverse : ∀ ξ ∈ W, ∀ᶠ η in 𝓝 ξ, Ψ (Φ η) = η
  back : ∀ ξ ∈ W, DifferentiableAt ℝ Ψ (Φ ξ)

lemma patch (hd : Geometry d) (hy : y ∈ d.surface) :
    ∃ (Φ : E (N-1) → E N), ∃ Ψ W, Patch d Φ Ψ W ∧
      ∀ᶠ x in 𝓝 y, x ∈ d.surface → x ∈ Φ '' W := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨F,G,hF,hFy,hρ,hG,hGy,hi,hj⟩ := boundary_coordinates hd hy T
  let Φ := G ∘ includeH (N-1)
  let Ψ := horizontal (N-1) ∘ F
  have h₀ : Φ 0 = y := by simp [Φ,hGy]
  have h₁ : Ψ y = 0 := by simp [Ψ,hFy]
  have hp : ContDiffAt ℝ 1 Φ 0 :=
    (show ContDiffAt ℝ 1 G (includeH (N-1) 0) by simpa).comp 0 (includeH _).contDiff.contDiffAt
  have hq := (horizontal (N-1)).contDiff.contDiffAt.comp y hF
  have ht : Tendsto Φ (𝓝 0) (𝓝 y) := by simpa only [h₀] using hp.continuousAt.tendsto
  have hv : Tendsto Ψ (𝓝 y) (𝓝 0) := by
    simpa only [h₁] using (show ContDiffAt ℝ 1 Ψ y from hq).continuousAt.tendsto
  have hz : ∀ᶠ ξ in 𝓝 0, Φ ξ ∈ d.surface ∧ Ψ (Φ ξ) = ξ := by
    have hu : Tendsto (includeH (N-1)) (𝓝 0) (𝓝 0) := by
      simpa using (includeH (N-1)).continuous.tendsto 0
    filter_upwards [hu.eventually hj,ht.eventually (T.near hd hy)] with ξ hj' hk
    have he : F (Φ ξ) = includeH _ ξ := hj'
    exact ⟨(coord_zero hd (T := T) hk).mp (by rw [← hρ,he,includeH_fst]),
      by simp only [Ψ,Function.comp_apply,he,horizontal_apply,includeH_snd]⟩
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp ((hp.eventually (by decide)).and
    (hz.eventually_nhds.and (ht.eventually (hq.eventually (by decide)))))
  refine ⟨Φ,Ψ,closedBall 0 r,⟨isCompact_closedBall ..,fun _ h => (hs h).1,
    fun _ h => ⟨(hs h).1.differentiableAt one_ne_zero,((hs h).2.1).mono fun _ e => e.1⟩,
    fun _ h => ((hs h).2.1).mono fun _ e => e.2,
    fun _ h => (hs h).2.2.differentiableAt one_ne_zero⟩,?_⟩
  filter_upwards [hi,hv.eventually (closedBall_mem_nhds _ hr)] with x he hx hx'
  have hh : includeH (N-1) (Ψ x) = F x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
    exact (hρ x |>.trans (T.base hd hx').1).symm
  exact ⟨Ψ x,hx,by rw [show Φ (Ψ x) = G _ from rfl,hh,he]⟩


end Corner.Tube
