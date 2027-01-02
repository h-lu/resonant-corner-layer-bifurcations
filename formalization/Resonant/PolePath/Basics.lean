module
public import Resonant.PolePath.Difference

@[expose] public noncomputable section
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)

include H₀

lemma inside : K ⊆ interior G.K := by
  obtain ⟨_,_,_,hl,_⟩ := H₀.graph
  exact hl.inside

lemma interval : ShapeInterval P.I K := by
  obtain ⟨_,_,_,hl,_⟩ := H₀.graph
  exact hl.interval

lemma xpos : 0 < x := by
  have ht := G.torus (interior_subset (inside H₀ H₀.mem))
  rw [← ht.2.2.1]
  exact ht.1.1

lemma points : ∀ᶠ i in R.l, Y i ∈ K ∧ 0 < T i ∧
    Quartic.Allowed v (G.Y (Y i)) (T i) (D i) ∧
    rapidWave (ShapeFrame.waves G (Y i) (T i) (N i) (D i)) := by
  obtain ⟨_,_,_,_,he⟩ := H₀.graph
  filter_upwards [he] with i hi
  exact ⟨hi.2.2.mem,hi.2.2.small.1,hi.2.2.allowed,hi.2.2.rapid⟩

lemma apart : ∀ᶠ i in R.l, Y i-x ≠ 0 := by
  obtain ⟨A,_,h⟩ := H₀.dist
  filter_upwards [R.pos,h] with i hp he hh
  have ht := he.1
  rw [hh,abs_zero,mul_zero] at ht
  exact (pow_pos hp _).not_ge ht

lemma nearby : Tendsto (fun i => Y i-x) R.l (𝓝 0) := by
  obtain ⟨A,_,h⟩ := H₀.dist
  have ht := (R.zero.pow 5).const_mul A
  rw [zero_pow (by decide),mul_zero] at ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => abs_nonneg _) (h.mono fun _ hi => hi.2))

lemma near : Tendsto Y R.l (𝓝 x) := by
  simpa only [sub_add_cancel,zero_add] using (nearby H₀).add_const x

lemma horizontal :
    Tendsto (fun i => (R.h i*x*N i)^2) R.l (𝓝 (v.a*s)) := by
  have hh := (G.torus (interior_subset (inside H₀ H₀.mem))).2.2.1
  simpa only [meridianK,hh] using H₀.track.first

lemma vertical :
    Tendsto (fun i => (R.h i*D i)^2) R.l (𝓝 (v.a*(1-s))) := H₀.track.second

end Corner.PolePath
