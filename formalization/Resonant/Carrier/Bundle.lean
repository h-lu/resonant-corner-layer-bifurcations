module
public import Resonant.Carrier.Lock

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma size_add (hh : 0 ≤ h) (hf : rapidWave f) (hg : rapidWave g) :
    size h (f+g) ≤ size h f + size h g := by
  have hz : dz (f+g) = dz f + dz g := funext fun z => funext fun x =>
    ((has_dz hf z x).add (has_dz hg z x)).deriv
  have hx : dx (f+g) = dx f + dx g := funext fun z => funext fun x =>
    ((has_dx hf z x).add (has_dx hg z x)).deriv
  rw [size,hz,hx,size,size]
  linarith only [wave_add hf hg,wave_add (dz_rapid hf) (dz_rapid hg),
    mul_le_mul_of_nonneg_left (wave_add (dx_rapid hf) (dx_rapid hg)) hh]

structure Approx (v : Normal) (M : Cylinder) (h B : ℝ) (f w : Wave) : Prop where
  rhs : rapidWave f
  sol : rapidWave w
  source : waveNorm f ≤ B
  bounded : size h w ≤ B
  equation : ∃ g, rapidWave g ∧ waveNorm g ≤ B*h ∧ Strong v M h (f+g) w

lemma Approx.pos (ha : Approx v M h B f w) : 0 ≤ B :=
  (wave_nonneg f).trans ha.source

lemma Approx.add (hh : 0 ≤ h) (ha : Approx v M h A f w) (hb : Approx v M h B g u) :
    Approx v M h (A+B) (f+g) (w+u) := by
  obtain ⟨a,ha',h₁,h₂⟩ := ha.equation
  obtain ⟨b,hb',h₃,h₄⟩ := hb.equation
  refine ⟨add_rapid ha.rhs hb.rhs,add_rapid ha.sol hb.sol,
    (wave_add ha.rhs hb.rhs).trans (add_le_add ha.source hb.source),
    (size_add hh ha.sol hb.sol).trans (add_le_add ha.bounded hb.bounded),
    a+b,add_rapid ha' hb',?_,?_⟩
  · rw [add_mul]
    exact (wave_add ha' hb').trans (add_le_add h₁ h₃)
  rw [add_add_add_comm]
  exact h₂.add ha.sol hb.sol h₄

lemma Approx.bound (ha : Approx v M h B f w) (hh : 0 ≤ h) :
    waveNorm w ≤ B := (le_size hh w).trans ha.bounded

lemma Approx.weak (ha : Approx v M h B f w) (hh : 0 ≤ h) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) :
    ‖FlatForm.core S M h hu ha.sol - bracket u f‖ ≤ B*h*size h u := by
  obtain ⟨g,hg,hb,he⟩ := ha.equation
  rw [he.apply hs (add_rapid ha.rhs hg) ha.sol hu,bracket_add hu ha.rhs hg,
    add_sub_cancel_left,Trial.norm_conj hu hg]
  exact (norm_bound hg hu).trans (mul_le_mul hb (le_size hh u) (wave_nonneg _) (mul_nonneg ha.pos hh))


end Corner.Carrier
