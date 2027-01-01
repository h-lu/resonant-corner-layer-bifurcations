module
public import Resonant.MeanSpec.Setup

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

lemma shift_eq (d : Data N) (p u : Field N) (x : E N) :
    shift d p u x - d.p x = u x - p x := by
  simp only [shift,Pi.sub_apply]
  ring

lemma z_eq (d : Data N) (p u : Field N) (h : ℝ) (x : E N) :
    Z d (fun _ => shift d p u) h x = 2*(u x-p x)/h := by rw [Z,shift_eq]

lemma mode_iff (he : Same d u f) :
    Mode (d.mean p) h u a φ ↔ Mode d h (shift d p f) a φ := by
  have ht (x) (hx : x ∈ d.Ω) : Corner.P d h (shift d p f) φ x = Corner.P (d.mean p) h u φ x := by
    rw [Corner.P,Corner.P,Lin,Lin,shift_eq,he (subset_closure hx)]
    rfl
  exact ⟨fun hm => ⟨hm.1,hm.2.1,fun x hx => (ht _ hx).trans (hm.2.2 _ hx)⟩,
    fun hm => ⟨hm.1,hm.2.1,fun x hx => (ht _ hx).symm.trans (hm.2.2 _ hx)⟩⟩

lemma level_iff (he : Same d u f) :
    Level (d.mean p) h u a ↔ Level d h (shift d p f) a :=
  exists_congr fun _ => mode_iff he

lemma count_iff {T : Set ℝ} (he : Same d u f) :
    Count (d.mean p) h u T n ↔ Count d h (shift d p f) T n := by
  unfold Count
  simp_rw [mode_iff he]
  rfl

lemma ordered_iff (he : Same d u f) :
    Ordered (d.mean p) h u i a ↔ Ordered d h (shift d p f) i a := by
  simp only [Ordered,level_iff he,count_iff he]

lemma separated_iff (he : Same d u f) :
    SeparatedAt (d.mean p) h u a L ↔ SeparatedAt d h (shift d p f) a L := by
  simp only [SeparatedAt,level_iff he,count_iff he]

lemma shift_res (hd : Geometry d) (hp : Smooth d.closed p)
    (hu : ClassicalField (d.mean p) u) (hx : x ∈ d.closed) (hh : 0 < h) :
    residual d (fun _ => shift d p u) h x =
      residual (d.mean p) (fun _ => u) h x + h*(Lap p x - Lap d.p x) := by
  have hl := (hp x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hr := (hd.mean_smooth x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  rw [residual,residual,F,F,shift_eq,shift,show Lap (u-(p-d.p)) x =
      Lap u x - Lap (p-d.p) x from (hu.1 _ hx).laplacian_sub (hl.sub hr),
    show Lap (p-d.p) x = Lap p x - Lap d.p x from hl.laplacian_sub hr,
    show (d.mean p).p = p from rfl,show (d.mean p).q = d.q from rfl]
  field_simp
  ring


end Corner.MeanSpec
