module
public import Resonant.Prescription.Comparison

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

open Physical Folds Reduce Crossing Away Isolate Locality
variable {E₁ E₂ : Base N} {u w₁ w₂ : Field N} {H₀ : ℕ → ℝ} {C : ℝ}
  {A₀ : Past N} {W : Refs N} {Y : Set (Field N)} {γ : ℝ} {I : ℕ → ℕ}

lemma on_pulses (hf : PulseFamily d D U γ r Y p) (hh : Down p.H) (hL : 0 < p.L)
    (hγ : 0 < γ) : Isolated d U p.H p.L γ 2 := by
  obtain ⟨b,hb,h⟩ := hf.2.1
  exact ⟨hh,hL,hγ,b,hb,Eventually.of_forall fun i => ⟨p.Ψ i,h i⟩⟩

def AlignedCounts (d : Data N) (U : Family N) (p : Pulses N) (A₀ : Past N)
    (I : ℕ → ℕ) :=
  ∀ᶠ i in atTop, let h := p.H i
    Count d h (U h) (Iio (-(h^p.L))) (I i) ∧
    ∀ u, Box u → Count (p.dataAt d u) h (adjusted p d A₀ i u h) (Iio (-(h^p.L/2))) (I i)

theorem aligned_counts (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hne : D.Nonempty) (hU : Reference v d D U) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p) (hh : Down p.H) (hL : 0 < p.L) (hγ : 0 < γ)
    (hm : FrozenMatch v p d D A₀) : ∃ I, AlignedCounts d U p A₀ I := by
  obtain ⟨hc,_,_,hreg,W,Z,χ,χb,b,hW,_,hs,hfrozen⟩ := hm
  obtain ⟨c,hc',hclose⟩ := uniform_compare hd hl hne hr hf hh hL hs
  have hu := uniform_adjusted hh hL hfrozen
  have hz := zero_mem p d
  have hW₀ := (hW.1.2.1 d hz D hl).1
  obtain ⟨I,hi⟩ := stable_indices hv hd hl hU hW₀ (on_pulses hf hh hL hγ)
  refine ⟨I,?_⟩
  filter_upwards [hi,hreg,hclose,hu,(down hh).eventually hW.1.1]
    with i hi hr₀ h₁ h₂ h₃
  refine ⟨hi.1,fun u hu => ?_⟩
  have h₀ := hh.1 i
  have he : p.dataAt d u ∈ cubeData p d := ⟨u,hu,rfl⟩
  let E₁ : Base N := ⟨d,hd⟩
  let E₂ : Base N := ⟨p.dataAt d u,(hc.1 _ he).1⟩
  have h₄ := (hr₀ (p.H i) ⟨by linarith,by linarith⟩ u hu).2
  exact match_count (at_of_regular E₁ h₀ (h₃ _ hz _ hl).1).spectrum
    (at_of_regular E₂ h₀ (h₃ _ he D hl).1).spectrum
    (at_of_regular E₂ h₀ h₄).spectrum (Real.rpow_pos_of_pos h₀ p.L) hc'.le
    hi.2.2 (h₁ u hu) (h₂ u hu) hi.2.1

end Corner.Prescription
