module
public import Resonant.Annulus.Select
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}
open Away Reduce Folds Nonlinear RankOne
variable {R : Regime ι} {B : Base N} {Ψ : ι → Field N} {l : ι → ℝ}
variable {E₀ F₀ Ψ₀ : ℕ → Field N} {J₀ : ℕ} {I : ℕ → ℕ} {Q : Condition}

def DataAt (d : Data N) (U : Family N) (H l : ℕ → ℝ) (Ψ : ℕ → Field N)
    (L γ : ℝ) (i : ℕ) :=
  Mode d (H i) (U (H i)) (l i) (Ψ i) ∧ Count d (H i) (U (H i)) {l i} 1 ∧
  (∀ c, Level d (H i) (U (H i)) c → c ≠ l i → 2*(H i)^L ≤ |c|) ∧
  2*(H i)^γ ≤ cube d (Ψ i)

structure Start (d : Data N) (U : Family N) (H l : ℕ → ℝ) (Ψ : ℕ → Field N)
    (L γ : ℝ) : Prop where
  down : Down H
  pos : 0 < L
  gamma : 0 < γ
  flat : SeqFlat H l
  mode : ∀ᶠ i in atTop, DataAt d U H l Ψ L γ i

lemma starting (hm : Isolated d U H L γ 2) :
    ∃ l Ψ, Start d U H l Ψ L γ := by
  obtain ⟨hh,hL,hγ,l,hf,h⟩ := hm
  choose! Ψ hΨ using fun i (hi : ∃ ψ, Mode d (H i) (U (H i)) (l i) ψ ∧
      Count d (H i) (U (H i)) {l i} 1 ∧
      (∀ c, Level d (H i) (U (H i)) c → c ≠ l i → 2*(H i)^L ≤ |c|) ∧
      2*(H i)^γ ≤ cube d ψ) => hi
  exact ⟨l,Ψ,hh,hL,hγ,hf,h.mono hΨ⟩

variable {l₀ : ℕ → ℝ} {d₀ J₂ : ℝ}

lemma Start.wave (hs : Start d U H l₀ Ψ₀ L γ) (hv : Calibrated v)
    (hd : Geometry d) (hl : Label d D) (hU : Reference v d D U) :
    ∃ a, Wave (centers hs.down) v ⟨d,hd⟩ D U U univ a l₀ Ψ₀ := by
  apply bounded_wave _ hv hl hU _ (hs.mode.mono fun _ hi => hi.1)
  have hf := Isolate.flat_zero (Isolate.at_center hs.down hs.flat)
  intro s h
  obtain ⟨P,hP⟩ := (Isolate.short_iff.mp
    (show ∀ᶠ z in Isolate.short H, l₀ z.1 ∈ s from hf h)).exists
  exact hP.mono fun i hi => hi 0 (by simpa using Real.rpow_nonneg (hs.down.1 i).le P)

def Built (d : Data N) (D : Set (E N)) (U : Family N) (γ ρ : ℝ)
    (Y : Set (Field N)) (p : Pulses N) :=
  Down p.H ∧ PulseFamily d D U γ ρ Y p ∧ ∃ n ε, Budget p n ε

theorem construct (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hU : Reference v d D U) (hs : Start d U H l₀ Ψ₀ L γ)
    (hy : Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) (ht : PulseTests v χ₁ χ₂ d₀ J₂) :
    ∃ A : Frame d D ρ, ∀ᶠ J in atTop, ∀ Q : Condition, Late Q →
      ∃ I, StrictMono I ∧ (∀ j, Q j (history I j) (I j)) ∧
        Built d D U γ ρ Y (pulses H J L χ₁ χ₂ Ψ₀ (one A χ₁ H Ψ₀) (two A χ₂ H) I) := by
  obtain ⟨n,ε,he,hy⟩ := hy
  obtain ⟨A⟩ := make_frame hd hl hr
  obtain ⟨a,b,hab⟩ := radii hd (χ₁ := χ₁) (χ₂ := χ₂) (fun χ h =>
    ⟨(ht.1 χ h).2.1,(ht.1 χ h).2.2.1⟩)
  obtain ⟨_,hw⟩ := hs.wave hv hd hl hU
  have h₁ := ht.1 χ₁ (by simp)
  have h₂ := ht.1 χ₂ (by simp)
  have hE := first_tame A hl h₁.1 h₁.2.1 hw
  have hF := second_tame (centers hs.down) ⟨d,hd⟩ A hl h₂.1 h₂.2.1
  have hc := Annulus.choose hs.down hab.pos hr.1 he b hE hF
    (Eventually.of_forall fun _ => compact_tests A hd hl _ _ _ _) n
  refine ⟨A,?_⟩
  filter_upwards [hc] with J hJ Q hq
  obtain ⟨B,I,q,h⟩ := hJ (fun j s i => DataAt d U H l₀ Ψ₀ L γ i ∧ Q j s i)
    (fun j s => hs.mode.and (hq j s))
  have hh := subseq_down hs.down q.mono
  have hb := q.budget (χ₁ := χ₁) (χ₂ := χ₂) (Ψ₀ := Ψ₀) hs.down hs.pos
  refine ⟨I,q.mono,fun j => (h j).2,hh,?_,n,ε,hb⟩
  exact family hd hl hr.2 (annuli A hl hs.down hab q L) hh
    ⟨l₀ ∘ I,subseq_flat q.mono hs.flat,fun i => (h i).1⟩ hb.terms hy
      (fun _ h => hb.small he h)

end Corner.Annulus
