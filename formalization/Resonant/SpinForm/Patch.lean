module
public import Resonant.SpinMoment.Close

@[expose] public noncomputable section
namespace Corner.SpinForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}
open SpinMoment (lag Stable)
open ShapeStrip (Block)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : Block v P} {x y z s : ℝ}

def Patch (S : Scale) (M : Cylinder) (h : ℝ) :=
  ∀ u : graph S.A, |energy (Strip.patch S M h) u| ≤ (1/2) * Rungs.weight M h u ∧
    ∃ d : ℝ, HasDerivAt (fun t => energy (Strip.patch S M (h*Real.exp t)) u) d 0 ∧
      ‖d‖ ≤ (1/2) * Rungs.weight M h u

lemma patch (hs : S.L.potential = v.lower) (hx : x ∈ interior G.K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Patch S (G.Y x) h := by
  have hk : {x} ⊆ interior G.K := singleton_subset_iff.mpr hx
  obtain ⟨k,A,_,ha⟩ := ShapePotential.tested hk isCompact_singleton hs
  obtain ⟨B,_,hb⟩ := ShapeSpeed.compact_factor G
  filter_upwards [ha,G.open_at,self_mem_nhdsWithin,
    (GroundForm.tiny A B k).eventually (ge_mem_nhds (by norm_num : 0 < (1:ℝ)/2))] with h he ho hh ht u
  have hi := interior_subset hx
  have hm := G.smooth (G.inside hi)
  have hl := hb x hi
  have hu := ho x hx
  have hf := mul_le_mul_of_nonneg_right ht (Rungs.weight_nn (G.Y x) h u)
  have hh' : 0 ≤ h := le_of_lt hh
  specialize he x (mem_singleton x)
  refine ⟨(PoleForm.tested_energy hm hh' hl he.1 u).trans hf,?_,?_,?_⟩
  · exact energy (ShapeSpeed.variation G S true (x,h)) u
  · exact ShapeSpeed.patch_deriv (q := (x,h)) hu u true
  rw [Real.norm_eq_abs]
  exact (PoleForm.tested_energy hm hh' hl (he.2 true) u).trans hf

lemma Patch.coercive (H : Patch S M h) : Coercive S M h := by
  intro m u
  rw [normE_sq,PoleForm.expand]
  have ht := (abs_le.mp (H u).1).1
  simp only [Rungs.weight,Rayleigh.mass] at ht
  rw [Rungs.weight,Rayleigh.mass]
  linarith only [ht,mul_le_mul_of_nonneg_right (le_abs_self S.d) (sq_nonneg ‖J S.A u‖),
    mul_nonneg (sq_nonneg (h*m)) (sq_nonneg ‖J S.A u‖)]

end Corner.SpinForm
