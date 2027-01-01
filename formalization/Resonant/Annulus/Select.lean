module
public import Resonant.Annulus.Choice
public import Resonant.Annulus.Cube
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

variable {J₁ : ℕ → ℕ}
namespace Chosen
variable (q : Chosen H E₀ F₀ a b ρ ε n J J₁ I) (hh : Down H) (hL : 0 < L)
include q hh hL

lemma estimate (hk : k ≤ n+i) (hk' : J₁ k ≤ J+i) :
    weight (pulses H J L χ₁ χ₂ Ψ₀ E₀ F₀ I) k i ≤ 2*H (I i) := by
  have hp := factors (pulses H J L χ₁ χ₂ Ψ₀ E₀ F₀ I)
    (i := i) ⟨hh.1 (I i),(q.size i).1⟩ hL hk'
  obtain ⟨h₁,h₂,h⟩ := q.ready i
  rw [weight,two_mul]
  exact add_le_add (scaled_peak h₁.reg hp.1 (h k hk hk').1)
    (scaled_peak h₂.reg hp.2 (h k hk hk').2)

lemma budget : Budget (pulses H J L χ₁ χ₂ Ψ₀ E₀ F₀ I) n ε := by
  refine ⟨fun i => ⟨(q.ready i).1,(q.ready i).2.1⟩,fun k hk i => ?_,fun k => ?_⟩
  · refine (q.estimate hh hL (hk.trans (Nat.le_add_right ..)) ?_).trans (q.size i).2.2.1
    exact (q.start k hk).trans (Nat.le_add_right ..)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (J₁ k)] with i hi ht
  have hb := q.estimate (χ₁ := χ₁) (χ₂ := χ₂) (Ψ₀ := Ψ₀) hh hL
    (hi.trans (Nat.le_add_left ..)) (ht.trans (Nat.le_add_left ..))
  exact ⟨hb.trans (q.size i).2.2.1,fun j hj => hb.trans
    ((q.size i).2.2.2 ⟨j,hj⟩).2.2⟩

end Chosen

lemma compact_gate (A : Frame d D ρ) (hd : Geometry d) (hl : Label d D) :
    HasCompactSupport A.gate :=
  (strip_compact hd hl _).of_isClosed_subset (isClosed_tsupport _) A.inner.supp

lemma compact_tests (A : Frame d D ρ) (hd : Geometry d) (hl : Label d D)
    (h : ℝ) (ψ : Field N) (χ₁ χ₂ : Line) :
    HasCompactSupport (A.first χ₁ h ψ) ∧ HasCompactSupport (A.second χ₂ h) := by
  have hc := compact_gate A hd hl
  exact ⟨hc.mul_right.mul_right,hc.mul_right⟩

def one (A : Frame d D ρ) (χ₁ : Line) (H : ℕ → ℝ) (Ψ₀ : ℕ → Field N) :=
  fun i => A.first χ₁ (H i) (Ψ₀ i)
def two (A : Frame d D ρ) (χ₂ : Line) (H : ℕ → ℝ) :=
  fun i => A.second χ₂ (H i)

lemma annuli (A : Frame d D ρ) (hl : Label d D) (hh : Down H)
    (hr : Radii d χ₁ χ₂ a b)
    (q : Chosen H (one A χ₁ H Ψ₀) (two A χ₂ H) a b ρ ε n J J₁ I) (L : ℝ) :
    Annuli d D ρ (pulses H J L χ₁ χ₂ Ψ₀ (one A χ₁ H Ψ₀) (two A χ₂ H) I) := by
  refine ⟨a,b,hr.pos,hr.lt,fun i => ?_⟩
  have ht := (q.size (i+1)).2.2.2 ⟨i,by omega⟩
  have hb := (q.size i).2.1
  refine ⟨ht.1,ht.2.1,hb,fun _ _ => (q.ready i).1.reg.contDiffAt,
    fun _ _ => (q.ready i).2.1.reg.contDiffAt,
    fun x hx => (A.both_off hl hr (hh.1 (I i)) hx.2 (Ψ₀ (I i))).1,
    fun x hx => (A.both_off hl hr (hh.1 (I i)) hx.2 (Ψ₀ (I i))).2,?_⟩
  intro y hy t ht
  exact A.both_at hl hr (hh.1 _) hb hy ht _

end Corner.Annulus
