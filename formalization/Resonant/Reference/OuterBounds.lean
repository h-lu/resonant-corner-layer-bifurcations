module
public import Resonant.Reference.Exterior
public import Resonant.Reference.Matching

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}

lemma Outer.bulk_error (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ) :
    Est K L (l+1) (Corner.residual d (bulk d ρ W l)) := by
  have hg := hw.bulk_est hd ht l
  have hs := hg.pde (d := d) ht.nonneg ht.upper ht.compact
    (fun _ hx => hd.mean_smooth _ (ht.sub hx).1) (fun _ hx => hd.gap_smooth _ (ht.sub hx).1)
  have he := (eps_pow K L l).times (hw.left_est hd hp ht l) (c := l+3) (by simp)
  apply (he.normalized.lower (by linarith : (l:ℝ)+1 ≤ l+3-2)).from_open
    hs.normalized.smooth (ht.sub.trans (off_dense hd)) (core_open hd)
  intro h hh y hy
  exact congrArg (· / h^2) (hw.residual (core_open hd) (core_off d)
    (fun _ hx => smooth_m hd _ (core_off d hx)) (fun _ hx => hp.scale _ (core_off d hx)) hy
    (hp.square y (core_off d hy)) (hp.eikonal y (core_off d hy)) l (eps_pos hh) (eps_sq hh)).symm

lemma Outer.bound (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ) :
    Est K L 0 (outside d.m γ ρ W l) :=
  (hw.bulk_est hd ht l).add ((hw.correction_est hp ht l).lower (by positivity))

lemma Outer.error (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ) :
    Est K L (l+1) (Corner.residual d (outside d.m γ ρ W l)) := by
  have hg := hw.bound hd hp ht l
  have hf := hw.bulk_est hd ht l
  have hh : Est K L (l+3) (outside d.m γ ρ W l - bulk d ρ W l) := by
    change Est K L (l+3) ((bulk d ρ W l + correction γ ρ W l) - bulk d ρ W l)
    rw [add_sub_cancel_left]
    exact hw.correction_est hp ht l
  have hu := residual_change (d := d) ht.compact (fun _ hx => hd.mean_smooth _ (ht.sub hx).1)
    ht.nonneg ht.upper hf hg hh
  rw [← sub_add_cancel (Corner.residual d (outside d.m γ ρ W l)) (Corner.residual d (bulk d ρ W l))]
  exact (hu.lower (by linarith)).add (hw.bulk_error hd hp ht l)

lemma Outer.control (hw : Outer (off d) γ ρ δ d.m q W) (hd : Geometry d)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) :
    Controlled d K L (outside d.m γ ρ W) := by
  intro l
  refine ⟨hw.bound hd hp ht l,(hw.error hd hp ht l).lower (by linarith),?_⟩
  have hi := (hw.bulk_steps ht l).lower (b := l+2) (by linarith)
  have ha := (hw.correction_est hp ht l).lower (b := l+2) (by linarith)
  have hb := (hw.correction_est hp ht (l+1)).lower (b := l+2) (by push_cast; linarith)
  change Est K L _ ((bulk d ρ W (l+1) + correction γ ρ W (l+1)) -
    (bulk d ρ W l + correction γ ρ W l))
  rw [add_sub_add_comm]
  exact hi.add (hb.sub ha)

lemma Outer.zero_eq (hw : Outer (off d) γ ρ δ d.m q W) :
    bulk d ρ W 0 = fixed d.m + headTerm q ρ := by
  ext h x
  simp [bulk,partialOuter,innerSum,trunc,value,hw.first,wave,pulse,fixed,headTerm,mul_assoc]

lemma Outer.first_error (hw : Outer (off d) γ ρ δ d.m q W)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ) :
    Est K L 3 (outside d.m γ ρ W l - (fixed d.m + headTerm q ρ)) := by
  have hb (i : ℕ) : Est K L 3 (bulk d ρ W i - bulk d ρ W 0) := by
    induction i with
    | zero => rw [sub_self]; exact zero_est K L _
    | succ i ih =>
      rw [← sub_add_sub_cancel _ (bulk d ρ W i)]
      exact ((hw.bulk_steps ht i).lower (by simp)).add ih
  rw [← hw.zero_eq]
  have hh := (hw.correction_est hp ht l).lower (b := 3) (by simp)
  change Est K L 3 ((bulk d ρ W l + correction γ ρ W l) - bulk d ρ W 0)
  rw [add_sub_right_comm]
  exact (hb l).add hh

lemma Outer.far (hw : Outer (off d) γ ρ δ d.m q W)
    (hp : Phase d γ ρ δ) (ht : RangeData d K L ρ) (l : ℕ)
    (hz : ∀ x ∈ K, q =ᶠ[𝓝 x] 0) : Est K L 3 (outside d.m γ ρ W l - fixed d.m) := by
  apply (hw.first_error hp ht l).congr
  refine Eventually.of_forall fun t x hx => ?_
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually (hz x hx)] with ⟨u,y⟩ hy
  have he : q y = 0 := hy
  simp [joint,headTerm,he]

end Corner.RefBuild
