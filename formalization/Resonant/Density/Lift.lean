module
public import Resonant.Density.Direction

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


variable {Y : ι → Field N} {κ : Type} {T : Regime κ} {π : κ → ι × ℝ} {δ : κ → ℝ}

abbrev input (R : Regime ι) (S : ι → Stage B) (Y : ι → Field N)
    (π : κ → ι × ℝ) (σ : Bool) (δ : κ → ℝ) (i : κ) :=
  direction (S (π i).1) (Y (π i).1) (current R (π i)) σ (δ i)

theorem rates (he : Estimates R S L A)
    (hs : ∀ᶠ i in R.l, Suitable D r (R.h i) (S i) (Y i))
    (ht : Tendsto π T.l (narrow R).l) (hh : ∀ i, T.h i = R.h (π i).1)
    (hd : ∀ᶠ i in T.l, 0 < δ i) (hd' : Cost T true δ)
    (hr : Cost T true (fun i => (δ i)⁻¹ • now S R Stage.error (π i)))
    (hc : σ = false → Cost T true (fun i => (δ i)⁻¹ * now S R Stage.val (π i))) :
    Response.Rates T σ (input R S Y π σ δ) := by
  have hh' : ∀ i, T.h i = (narrow R).h (π i) := hh
  have hg := probe_cost (B := B) (hs.mono fun _ hi => hi.1)
  have hi := flat_zero (narrow_var R)
  have hinv := from_move hi (Isolate.inv (move hi))
  have hlow := ht.eventually (lower he hs)
  refine ⟨?_,pull (σ := π) he.line.vec ht hh',pull (σ := π) he.inverse ht hh',
      pull (σ := π) (profile_path he 0).val ht hh',?_,
      pull (σ := π) he.inverse_cubic ht hh',?_,hd',hr,hc⟩
  · filter_upwards [ht.eventually he.frames,hd,hlow,T.pos] with i hf hd hs hp
    rw [← hh i] at hs
    exact signs hf ((by positivity : 0 < T.h i^(2*N+3)/2).trans_le hs) hd σ
  · exact (pull (σ := fun i => (π i).1) (S := T) hg ((shrink_fst R).comp ht) hh).smul
      ((pull (σ := π) (S := T) hinv ht hh').mul (Cost.const T (sign σ)))
  apply Cost.of_le ((inv_power T (↑(2*N+3:ℕ))).mul_left (Cost.const T (2:ℝ)))
  filter_upwards [ht.eventually he.frames,ht.eventually ((time_down hi).eventually
    (Ioo_mem_nhdsGT zero_lt_one)),hlow,T.pos] with i hf ht hs hp
  rw [← hh i] at hs
  change _ ≤ ‖2 * (T.h i ^ (↑(2*N+3:ℕ):ℝ))⁻¹‖
  rw [Real.rpow_natCast]
  exact (inverse_effect _ _ σ _ hf.margin.reg.pos ht.2.le (pow_pos hp _) hs).trans
    (le_abs_self _)

end Corner.Density
