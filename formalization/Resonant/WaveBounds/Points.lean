module
public import Resonant.WaveBounds.Tame

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}


structure Point (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (ψ : Traveling) (c C : ℝ) where
  h : ℝ
  n : ℕ
  band : Doublet.BandAt v M S L c C h
  near : NearEnergy v M L c h n 0
  frame : PairFrame v M L h n 0 (ψ h n 0)

namespace Point

variable (q : Point v M S L ψ c C)

def window := q.band.point q.near
def momentum := meridianK M q.h q.n
def wave := ψ q.h q.n 0

lemma space : ∃ e d, Compass.Space v M L q.h q.n 0 e d := Compass.space q.band q.near

def first := q.space.choose
def second := q.space.choose_spec.choose

lemma basis : Compass.Space v M L q.h q.n 0 q.first q.second :=
  q.space.choose_spec.choose_spec

lemma normal : waveNorm q.wave = 1 := by
  rw [wave,waveNorm,q.frame.2.1,Complex.one_re,Real.sqrt_one]

lemma eq : q.wave =
    bracket q.first q.wave • q.first + bracket q.second q.wave • q.second := by
  have hh := q.basis
  obtain ⟨α,β,he⟩ := Compass.frame_in hh q.frame
  rw [wave,he,Quartic.combine hh.fst hh.fst hh.snd,Quartic.combine hh.snd hh.fst hh.snd,
    hh.left_norm,hh.right_norm,hh.orth,hh.toDuo.symm]
  simp

lemma coord (he : CMode v M q.h 0 a f) : ‖bracket f q.wave‖ ≤ 1 :=
  (Quartic.norm_bound (g := q.wave) he.1 q.frame.1).trans_eq (by rw [Trial.normal he,q.normal,mul_one])

end Point

abbrev regime (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (ψ : Traveling)
    (c C : ℝ) : Regime (Point v M S L ψ c C) :=
  ⟨comap Point.h (𝓝[>] (0:ℝ)),Point.h,tendsto_comap⟩

lemma uniform (hr : Compass.Ready v M S L ψ c C) {P : ℝ → ℕ → Prop}
    (he : ∀ᶠ q in (regime v M S L ψ c C).l, P q.h q.n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, NearEnergy v M L c h n 0 → P h n := by
  change ∀ᶠ q : Point v M S L ψ c C in comap Point.h (𝓝[>] (0:ℝ)), P q.h q.n at he
  rw [eventually_comap] at he
  filter_upwards [hr.bands,he] with h hh ht n hn
  exact ht ⟨h,n,hh.1,hn,(hh.2 n hn).1⟩ rfl


end Corner.WaveBounds
