module
public import Resonant.Cluster.Reference
public import Resonant.Cluster.Interval
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
def Central (β : Weight B) (U : Family N) (c : Line) (h a : ℝ) (k : ℕ) :=
  WCount B.d U β.field c h (Icc (-a/4) (a/4)) k ∧
    ∀ μ f, WMode B.d U β.field c h μ f → |μ| ≤ a/4 ∨ a ≤ |μ|

def Static (β : Weight B) (U : Family N) (c : Line) (h a r : ℝ) (I : Set ℝ) (k : ℕ) :=
  I ⊆ Icc (-r) r ∧ WCount B.d U β.field c h I k ∧
    ∀ μ f, WMode B.d U β.field c h μ f → μ ∉ I →
      a ≤ |μ| ∧ ∀ z ∈ I, a ≤ |μ-z|

lemma Spectrum.normalized (A : Spectrum β U h) (hc : 0 < c h) (i : ℕ) :
    ∃ f, WMode B.d U β.field c h (A.val i) f := by
  refine ⟨_,scalar_mode (a := (Real.sqrt (c h))⁻¹) (A.mode i) ?_⟩
  rw [inv_pow,Real.sq_sqrt hc.le,mul_inv_cancel₀ hc.ne',Pi.one_apply]

structure Initial (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) (a : ℝ) : Prop where
  center : Center β h u T D l (a/2)
  gap : Gap β h u T D 0 a
  norm : ‖D‖ ≤ a/4
  bound : ∀ j, |l j| ≤ a/4

lemma Central.initial (H : Central β U c h a k) (ht : At B U h) (hc : 0 < c h)
    (ha : 0 < a) :
    ∃ T : Frame B k, ∃ D l, Initial β h (ref B U h) T D l a := by
  obtain ⟨A⟩ := spectrum β ht.pos ht.field
  rw [← A.ref_eq ht]
  obtain ⟨M⟩ := band_of_count A bddAbove_Icc hc H.1
  have hi (μ : ℝ) : μ ∈ Icc (-a/4) (a/4) ↔ |μ| ≤ a/4 := by
    rw [mem_Icc,abs_le,neg_div]
  have hg (i : ℕ) (hh : A.val i ∉ Icc (-a/4) (a/4)) : a ≤ |A.val i| := by
    obtain ⟨f,hf⟩ := A.normalized hc i
    exact (H.2 _ _ hf).resolve_left (mt (hi _).mpr hh)
  refine ⟨M.put,M.block,fun j => A.val (M.ix j),M.center (half_pos ha) ?_,
    M.spans.gap M.invariant ha ?_,M.block_bound (by positivity) (fun μ => (hi μ).mp),
    fun j => (hi _).mp (M.mem j)⟩
  · intro i hh
    have h := hg i hh
    refine ⟨by linarith,fun μ hm => ?_⟩
    linarith [(hi _).mp hm,abs_sub_abs_le_abs_sub (A.val i) μ]
  · intro i hh
    simpa only [sub_zero] using hg i hh

lemma Static.initial (H : Static β U c h a r I k) (ht : At B U h) (hc : 0 < c h)
    (ha : 0 < a) :
    ∃ T : Frame B k, ∃ D l, Center β h (ref B U h) T D l a ∧
      (∀ j, |l j| ≤ r) ∧ Selected β U h (ref B U h) I T D a := by
  obtain ⟨A⟩ := spectrum β ht.pos ht.field
  rw [← A.ref_eq ht]
  have hI := bddAbove_Icc.mono H.1
  obtain ⟨M⟩ := band_of_count A hI hc H.2.1
  have hg (i : ℕ) (hh : A.val i ∉ I) : a ≤ |A.val i| ∧ ∀ z ∈ I, a ≤ |A.val i - z| := by
    obtain ⟨f,hf⟩ := A.normalized hc i
    exact H.2.2 _ _ hf hh
  exact ⟨_,_,_,M.center ha hg,fun j => abs_le.mpr (H.1 (M.mem j)),
    ⟨⟨A,rfl,M.spans,fun i hh => (hg i hh).1⟩,hI,ha,M.invariant⟩⟩


end Corner.Cluster
