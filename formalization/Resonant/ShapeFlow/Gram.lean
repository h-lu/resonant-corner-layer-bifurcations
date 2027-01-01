module
public import Resonant.ShapeFlow.Chain

@[expose] public noncomputable section
namespace Corner.ShapeFlow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple
open Harmonics.Amplitude (color)
variable {L Q : Action} {W₁ T₁ : Plane → Wave}
open Finset
variable {Z : Powers} {Y₀ : Terms} {E₀ : Energy}

lemma right_re (ha : Amp I A) (hb : Amp I B) (hp : p ∈ Sector I) :
    (bracket (A p) (B p)).re = (bracket (B p) (A p)).re := by
  rw [← Quartic.bracket_conj (ha.rapid hp) (hb.rapid hp),Complex.conj_re]

lemma target_im (A : Terms) (n : ℕ) (p : Plane) : (target A n p).im = 0 := by
  simp [target]

lemma target_re (A : Terms) (n : ℕ) (p : Plane) :
    (target A n p).re = -(cross A n p).re/2 := by
  simp [target]

lemma Series.overlap (H : Series v I Z Y₀ E₀) (n : ℕ) (hp : p ∈ Sector I) :
    (bracket (Ripple.ground v) (Y₀ n p)).im = 0 := by
  cases n with
  | zero =>
    have he := congrArg Complex.im (Quartic.bracket_conj ((H.amp 0).rapid hp) ((H.amp 0).rapid hp))
    rw [Complex.conj_im,H.ground] at he
    rw [H.ground]
    linarith
  | succ n => rw [H.phase n p hp,target_im]

theorem Series.gram (H : Series v I Z Y₀ E₀) (n : ℕ) (hp : p ∈ Sector I) :
    (∑ i ∈ range (n+1+1), (bracket (Y₀ i p) (Y₀ (n+1-i) p)).re) = 0 := by
  have he : (cross Y₀ n p).re =
      ∑ i ∈ range n, (bracket (Y₀ (i+1) p) (Y₀ (n-i) p)).re := by
    simp only [cross,Finset.sum_apply,Complex.re_sum]
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.add_sub_add_right,tsub_zero,tsub_self]
  rw [← he,right_re (H.amp (n+1)) (H.amp 0) hp,H.ground,H.phase n p hp,target_re]
  ring

lemma reduced_eq (Z : Powers) (e : Energy) (n : ℕ) (p : Plane) (f : Wave) :
    reduced Z e (n+1) p f =
      (mom p)^(n+2) • Z (n+1) p f - (mom p)^2 • e (n+1) p • f := by
  change mom p • mom p • higher Z e n p f = _
  rw [higher,smul_sub,smul_sub,smul_smul (mom p) (mom p),
    smul_smul (mom p * mom p),smul_smul (mom p) (mom p),pow_add,sq]
  rw [mul_comm (mom p * mom p)]
  
end Corner.ShapeFlow
