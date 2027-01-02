module
public import Resonant.Shore.Implicit

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


def planeL (N : ℕ) : E N →L[ℝ] E N × ℝ :=
  (ContinuousLinearMap.id ℝ (E N)).prod 0

lemma frame_invertible {F : E N → E N × ℝ}
    (hp : gradient p (F x).1 ≠ 0) (hf : ContDiffAt ℝ ∞ p (F x).1)
    (hc : ContDiffAt ℝ ∞ F x)
    (he : frame p ∘ F =ᶠ[𝓝 x] planeL N) :
    (fderiv ℝ (frame p) (F x)).IsInvertible := by
  have hh := (frame_reg hf hp (F x).2).differentiableAt (by simp)
  have hv := fderiv_comp x hh (hc.differentiableAt (by simp))
  rw [he.fderiv_eq,(planeL N).fderiv] at hv
  let L := fderiv ℝ (frame p) (F x)
  have hl (w : E N × ℝ) : (L w).2 = fderiv ℝ p (F x).1 w.1 := by
    have h₁ := ((flow_reg hf hp (F x).2).differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.prodMk ((hf.differentiableAt (by simp)).hasFDerivAt.comp (F x) hasFDerivAt_fst)
    exact congrArg Prod.snd (DFunLike.congr_fun h₂.fderiv w)
  apply invertible
  apply (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr
  rintro ⟨v,t⟩
  let u := gradient p (F x).1
  let w := plane ((t / fderiv ℝ p (F x).1 u) • u)
  have hu : (L w).2 = t := by
    rw [hl]
    unfold w plane
    dsimp
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (grad_dir_pos hp).ne']
  refine ⟨fderiv ℝ F x (v - (L w).1) + w,?_⟩
  change L (_ + w) = _
  rw [map_add,show L (fderiv ℝ F x _) = plane (v - (L w).1) from
    (DFunLike.congr_fun hv (v - (L w).1)).symm]
  exact Prod.ext (sub_add_cancel ..) ((zero_add _).trans hu)

lemma coords_tracks (M : Motion atTop B d P Q) (hx : ∀ i, X i ∈ frontier d.Ω)
    (hx' : x ∈ frontier d.Ω) (ht : Tendsto X atTop (𝓝 x))
    (hw : ∀ i, Wall (B i) r) (hw' : Wall d r)
    (hs : ∀ i, |depth (B i) (Y i)| < r)
    (he : ∀ i, P i (X i) = foot (B i) (Y i))
    (hy : Tendsto (fun i => depth (B i) (Y i)) atTop (𝓝 s)) (hs' : |s| < r)
    (k : ℕ) :
    Tracks atTop Y (ray d x s) k (fun i => coords (B i)) (coords d) := by
  obtain ⟨p,hr,_⟩ := Coast.fixed M.limit
  have ht' : Tendsto (fun i => foot (B i) (Y i)) atTop (𝓝 x) :=
    (M.direct (.of_forall fun i => frontier_subset_closure (hx i)) ht 0).value.congr'
      (.of_forall he)
  have hy' := (hw'.local_data _ hx' _ hs').1
  have hπ : foot d (ray d x s) = x := congrArg Prod.fst hy'
  have hf : ContDiffAt ℝ ∞ (coords d) (ray d x s) :=
    (hw'.regular M.limit ((hw'.unique M.limit hx' hs').1.trans_lt hs')).1
  have hs₁ (i) : ContDiffAt ℝ ∞ (coords (B i)) (Y i) :=
    ((hw i).regular (M.valid i) ((foot_ray (M.valid i) _).2.symm.trans_lt (hs i))).1
  have hp : Defines d p (foot d (ray d x s)) := by rw [hπ]; exact hr.edge _ hx'
  have hq := hr.smooth _ (frontier_subset_closure (foot_info M.limit (ray d x s)).1)
  have h₁ : frame p ∘ coords d =ᶠ[𝓝 (ray d x s)] planeL N :=
    frame_right M.limit hp hq hf.continuousAt
  have hi := frame_invertible hp.nz hq hf h₁
  have h₂ (i) : frame (p ∘ Q i) ∘ coords (B i) =ᶠ[𝓝 (Y i)] planeL N := by
    have hh := pull_defining (M.coord i) M.limit (M.valid i) hr
    have ha := (foot_info (M.valid i) (Y i)).1
    exact frame_right (M.valid i) (hh.edge _ ha) (hh.smooth _ (frontier_subset_closure ha))
      (hs₁ i).continuousAt
  refine implicit_tracks ?_ (.of_forall hs₁) hf (.of_forall h₂) h₁ hi ?_
  · rw [hy']; exact ht'.prodMk_nhds hy
  rw [hy']
  have ha := Coast.pulled M hr.smooth (fun i => frontier_subset_closure (hx i))
    (frontier_subset_closure hx') ht (k+1)
  simp_rw [he] at ha
  exact frame_tracks ht' hy ha (hr.edge _ hx').nz

end Corner.Shore
