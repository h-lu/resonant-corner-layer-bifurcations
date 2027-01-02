module
public import Resonant.ModeShell.Radius

@[expose] public noncomputable section
namespace Corner.ModeShell
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

def core (Z : ι → ℤ) (N : ι → ℕ) (r : ℝ) := fun i => disk (Z i) (N i) r
def edge (Z : ι → ℤ) (N : ι → ℕ) (r b : ℝ) := fun i => layer (Z i) (N i) r b
def widen (b t : ℝ) := b*(1+t)

def Clear (R : Regime ι) (S : Scale) (M : Cylinder) (P : ι → ℕ)
    (F : ι → Set Meridian.Index) :=
  ∃ δ > 0, ∀ᶠ i in R.l, ∀ q ∈ F i, δ ≤ |value S M (R.h i) (P i) q|

structure Guard (R : Regime ι) (S : Scale) (M : Cylinder) (P N : ι → ℕ)
    (Z : ι → ℤ) (r b : ℝ) : Prop where
  pos : 0 < b
  inner : 2*b < r
  outer : r+2*b ≤ 1
  clear : Clear R S M P (edge Z N r (2*b))

lemma Clear.subset (h : Clear R S M P I₀) (hs : ∀ i, K₀ i ⊆ I₀ i) : Clear R S M P K₀ := by
  obtain ⟨δ,hd,he⟩ := h
  exact ⟨δ,hd,he.mono fun i hi q hq => hi q (hs i hq)⟩

lemma widen_le (hb : 0 < b) (ht : t ∈ Ico (0:ℝ) 1) : widen b t ≤ 2*b := by
  unfold widen
  nlinarith only [ht.2,hb]

lemma widen_lt (hb : 0 < b) (ht : t < s) : 0 < widen b s - widen b t :=
  sub_pos.mpr (mul_lt_mul_of_pos_left (by linarith) hb)

lemma Guard.zone (G : Guard R S M P N Z₀ r b) :
    Zone R S M P N (fun t => edge Z₀ N r (widen b t)) := by
  constructor
  · intro t ht
    refine (cover (show r+2*b ≤ 1 from G.outer) R Z₀ N).subset ?_
    filter_upwards with i q hq
    exact increasing _ _ (add_le_add_right (widen_le G.pos ht) r) hq.1
  · intro t _ s _ hts
    exact ⟨_,widen_lt G.pos hts,Eventually.of_forall fun i => between _ _ _ _ _⟩
  intro t ht
  refine G.clear.subset ?_
  intro i q hq
  exact ⟨increasing _ _ (add_le_add_right (widen_le G.pos ht) r) hq.1,
    fun hx => hq.2 (increasing _ _ (sub_le_sub_left (widen_le G.pos ht) r) hx)⟩

lemma Guard.radius (G : Guard R S M P N Z₀ r b) : 0 < r :=
  (mul_pos two_pos G.pos).trans G.inner

lemma Guard.decay (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hu : Centered R Z₀ U) :
    Negligible R (fun i => normE M (R.h i) (cut (edge Z₀ N r b) Y i)) := by
  have hs (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ∃ a > 0, ∀ᶠ i in R.l, Far (edge Z₀ N r (widen b t) i) (Z₀ i) (a*N i) := by
    refine ⟨_,sub_pos.mpr ((widen_le G.pos ht).trans_lt G.inner),?_⟩
    filter_upwards with i q hq
    exact (layer_iff.mp hq).1.le
  simpa only [widen,add_zero,mul_one] using G.zone.separated E H he hy hu hs

end Corner.ModeShell
