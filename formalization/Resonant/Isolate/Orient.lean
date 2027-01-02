module
public import Resonant.Isolate.Motion
public import Resonant.Isolate.Tracking

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
variable {flat : Bool} {Y W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup W]

def Oriented (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (v : X B) :=
  UnitAt B U h i v ∧ 0 < moment v

def vector (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) : X B :=
  if he : ∃ v, Oriented B U h i v then he.choose else 0

lemma oriented_unique (hm : Margin B U h i a) (hv : Oriented B U h i v)
    (hw : Oriented B U h i w) : w = v := by
  refine ((hm.simple hv.1.fixed hv.1.norm).sign hw.1.fixed hw.1.norm).resolve_right ?_
  intro he
  have h : 0 < moment (-v) := he ▸ hw.2
  simp only [moment,neg_mul_neg,map_neg,neg_apply] at h
  exact (neg_pos.mp h).not_ge hv.2.le

lemma vector_eq (hm : Margin B U h i a) (hv : Oriented B U h i v) : vector B U i h = v := by
  have he : ∃ v, Oriented B U h i v := ⟨v,hv⟩
  rw [vector,dite_eq_left he]
  exact oriented_unique hm hv he.choose_spec

lemma moment_smooth (B : Base N) : ContDiff ℝ ω (moment (B := B)) := by
  unfold moment
  fun_prop

lemma vector_smooth (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (hm : ∀ᶠ r in 𝓝 h, Margin B U r i a)
    (hv : Oriented B U h i v) :
    ContDiffAt ℝ ∞ (level B U i) h ∧ ContDiffAt ℝ ∞ (vector B U i) h := by
  obtain ⟨hl,w,hw,hk⟩ := local_frame hs ht (hm.self_of_nhds.simple hv.1.fixed hv.1.norm)
  have hc := hk.self_of_nhds.1
  have hp : ∀ᶠ t in 𝓝 h, 0 < moment (w t) :=
    ((moment_smooth B).continuous.continuousAt.comp hc.continuousAt).eventually
      (lt_mem_nhds (show 0 < moment (w h) by rw [hw]; exact hv.2))
  refine ⟨?_,hc.congr_of_eventuallyEq ?_⟩
  · rw [funext (level_eq B U i)]
    exact (contDiffAt_id.pow 2).mul hl
  filter_upwards [hk,hp,hm] with t hk hp hm
  exact vector_eq hm ⟨⟨hk.2.2,hk.2.1⟩,hp⟩

lemma orient (ht : At B U h) (i : ℕ) (v : X B) :
    ∃ w, UnitAt B U h i w ∧ 0 ≤ pair B v w := by
  obtain ⟨z,hz,hf⟩ := ht.fixed i
  obtain ⟨w,hw,he⟩ := hf.unit (norm_ne_zero_iff.mp (hz ▸ one_ne_zero))
  rcases le_total 0 (pair B v w) with hp|hp
  · exact ⟨w,⟨he,hw⟩,hp⟩
  refine ⟨(-1:ℝ) • w,⟨he.smul _,?_⟩,?_⟩
  · simp [hw]
  · simpa using hp


structure Frame (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (a b : ℝ) : Prop where
  margin : Margin B U h i a
  unit : UnitAt B U h i (vector B U i h)
  lower : b / 2 < moment (vector B U i h)
  pos : 0 < b

lemma Frame.oriented (hf : Frame B U h i a b) : Oriented B U h i (vector B U i h) :=
  ⟨hf.unit,lt_trans (half_pos hf.pos) hf.lower⟩

lemma vector_lower (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i)) :
    ∀ᶠ i in R.l, Frame B U (timeH (R.h i) (τ i)) (I i) (R.h i ^ L) (R.h i ^ A₀) := by
  let r := fun i => timeH (R.h i) (τ i)
  let P := fun i w => UnitAt B U (r i) (I i) w ∧ 0 ≤ pair B (z i) w
  let W := fun i => if hk : ∃ w, P i w then hk.choose else 0
  have hm := power_window hs he hw ht hi hc
  have hu : ∀ᶠ i in R.l, P i (W i) := by
    filter_upwards [hm] with i h'
    have hk : ∃ w, P i w := orient h'.reg (I i) (z i)
    rw [show W i = hk.choose from dite_eq_left hk]
    exact hk.choose_spec
  filter_upwards [hm,hu,R.pos,moment_lower (z' := W) hs he hw ht hi hc hu] with i hm hu hp hh
  have hq := Real.rpow_pos_of_pos hp A₀
  have he' := vector_eq hm (v := W i) ⟨hu.1,(half_pos hq).trans hh⟩
  exact ⟨hm,he'.symm ▸ hu.1,by rw [he']; exact hh,hq⟩

lemma frames (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (hi : Isolated B.d U H L A₀ 1) :
    ∃ (I : ℕ → ℕ) (v : ℕ → X B), SeqFlat H (fun i => level B U (I i) (H i)) ∧
      (∀ᶠ i in atTop, Center B U (H i) (I i) L A₀ (v i)) ∧
      ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ p →
        Frame B U (timeH (H i) t) (I i) (H i ^ L) (H i ^ A₀) := by
  obtain ⟨I,v,hf,hc⟩ := seed hs he hi
  exact ⟨I,v,hf,hc,short_iff.mp
    (vector_lower (R := regime hi.1) (I := fun x => I x.1) (z := fun x => v x.1)
      (L := L) (A₀ := A₀) hs he hw (short_time hi.1) (at_center hi.1 hf)
      ((short_fst H).eventually hc))⟩

end Corner.Isolate
