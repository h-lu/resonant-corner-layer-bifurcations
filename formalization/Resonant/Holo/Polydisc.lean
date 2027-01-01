module
public import Resonant.Holo.Strips
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff Real
set_option autoImplicit false
set_option maxHeartbeats 280000
variable {Y V W : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {r : ℝ} {z : ℂ}
variable {D α : Type} {e : D → Y} {S : Set Y} {y : Y}
    {L : α → V →L[ℂ] W} {f : Y → V}

def shift (e : D → Y) (φ : D → Y →L[ℂ] ℂ) (y : Y) (s : Finset D) (u : Y) :=
  y + ∑ i ∈ s, φ i u • e i

lemma shift_cont (φ : D → Y →L[ℂ] ℂ) (s : Finset D) :
    Continuous (shift e φ y s) :=
  continuous_const.add (continuous_finsetSum _ (fun i _ => (φ i).continuous.smul continuous_const))

lemma separate_analytic [CompleteSpace V] [CompleteSpace W] (he : Separates L)
    (ho : IsOpen S) (hy : y ∈ S) (hc : ContinuousOn f S) (hs : Separate S e L f)
    (φ : D → Y →L[ℂ] ℂ) (s : Finset D) :
    AnalyticAt ℂ (f ∘ shift e φ y s) 0 := by
  induction s using Finset.induction_on generalizing V α S with
  | empty =>
    simpa [Function.comp_def,shift] using
      (analyticAt_const (𝕜 := ℂ) (v := f y) (x := (0:Y)))
  | @insert i s hi ih =>
    obtain ⟨r,hr,T,hT,ht,hu⟩ := strip ho hy (e i)
    obtain ⟨F,hF,ha⟩ := bundle (S := T) (fun x (p : Rim r) => f (x + p.val • e i))
      (fun x hx p => (hc.continuousAt (ho.mem_nhds
        (hu x hx p (sphere_subset_closedBall p.2)))).comp
          (f := fun q : Y × Rim r => q.1 + q.2.val • e i) (by fun_prop))
    have hb := ih (he.rim r) hT ht hF (hs.rim hT (e i) hu ha)
    have hz := (φ i).analyticAt 0
    have h0 : ‖φ i 0‖ < r := by simpa using hr
    apply (analytic_recover hr hz h0 hb).congr
    have h1 : shift e φ y s 0 = y := by simp [shift]
    filter_upwards [(shift_cont (e := e) (y := y) φ s).continuousAt.preimage_mem_nhds
      (x := 0) (hT.mem_nhds (h1.symm ▸ ht)),
      hz.continuousAt.norm.eventually (gt_mem_nhds h0)] with x hx hxr
    have hx' : shift e φ y s x ∈ T := hx
    apply he
    intro a
    have hd : DifferentiableOn ℂ (fun w : ℂ =>
        L a (f (shift e φ y s x + w • e i))) (closedBall 0 r) :=
      fun w hw => (hs _ i w (hu _ hx' w hw) a).differentiableWithinAt
    have h2 : shift e φ y (insert i s) x = shift e φ y s x + φ i x • e i := by
      simp only [shift,Finset.sum_insert hi,add_comm (φ i x • e i),add_assoc]
    simp only [Function.comp_apply,h2]
    exact recovered hr (show ‖φ i x‖ < r from hxr) (L a) (F (shift e φ y s x))
      _ (fun p => congrArg (L a) (ha _ hx' p)) hd


end Corner.Holo
