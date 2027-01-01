module
public import Resonant.PoleForm.Weight

@[expose] public noncomputable section
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers

variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)

def correction (G : Block v P) (u : graph S.A) (p : Plane) :=
  energy (Strip.patch S (G.Y p.1) p.2) u

include H₀ hs
lemma regular (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ K, ∀ u : graph S.A,
      PoleSource.Control (correction G u) (r,h) (ε * Rungs.weight (G.Y r) h u) := by
  obtain ⟨k,A,_,ha⟩ := ShapePotential.tested (inside H₀) (PoleSource.domain H₀).compact hs
  obtain ⟨B,_,hb⟩ := ShapeSpeed.compact_factor G
  filter_upwards [ha,G.open_at,self_mem_nhdsWithin,
    (GroundForm.tiny A B k).eventually (ge_mem_nhds hε)] with h he ho hh ht r hr u
  have hi := interior_subset (inside H₀ hr)
  have hm := G.smooth (G.inside hi)
  have hl := hb r hi
  have hu := ho r (inside H₀ hr)
  have hf := mul_le_mul_of_nonneg_right ht (Rungs.weight_nn (G.Y r) h u)
  have hh' : 0 ≤ h := le_of_lt hh
  refine ⟨(tested_energy hm hh' hl (he r hr).1 u).trans hf,fun τ => ?_⟩
  exact ⟨_,ShapeSpeed.patch_deriv (q := (r,h)) hu u τ,
    (tested_energy hm hh' hl ((he r hr).2 τ) u).trans hf⟩

lemma patch_small (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |correction G u (x,R.h i)| ≤ ε * Rungs.weight (G.Y x) (R.h i) u := by
  filter_upwards [R.down.eventually (regular H₀ hs hε)] with i hi u
  exact (hi x H₀.mem u).val

lemma patch_diff (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |correction G u (Y i,T i) - correction G u (x,R.h i)| ≤
        ε * |Y i-x| * Rungs.weight (G.Y x) (R.h i) u := by
  obtain ⟨A,hA,ha⟩ := PoleSource.rectangle (Z := ℝ) H₀
  have hd : 0 < ε/(2*A) := by positivity
  filter_upwards [ha,comparable (S := S) H₀,stage H₀,
    PoleSource.small H₀ (regular H₀ hs hd)] with i hi he hk ht u
  have hu := Rungs.weight_nn (G.Y x) (R.h i) u
  refine (hi (correction G u) ((ε/(2*A))*(2 * Rungs.weight (G.Y x) (R.h i) u))
    (by positivity) ?_).trans_eq ?_
  · intro r hr h hh τ
    obtain ⟨d,h₁,h₂⟩ := (ht _ hh _ (hk hr) u).slope τ
    exact ⟨d,h₁,h₂.trans (mul_le_mul_of_nonneg_left (he _ hr _ hh u) hd.le)⟩
  field_simp
  <;> ring

end Corner.PoleForm
