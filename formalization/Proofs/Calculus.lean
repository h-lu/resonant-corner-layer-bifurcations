module
public import Waves.Analysis

/-! Classical coordinate calculus on an open neighborhood, including the
pointwise linearity required for deficits on the physical domain. -/
public noncomputable section

namespace Tangential
open Set Filter Topology
open scoped ContDiff

variable {f g : Field} {p : Pt}

lemma dx_eq (hf : DifferentiableAt ℝ f p) :
    dx f p = fderiv ℝ f p (1,0) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

lemma dy_eq (hf : DifferentiableAt ℝ f p) :
    dy f p = fderiv ℝ f p (0,1) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

lemma contDiff_dx {m n : ℕ∞ω} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (dx f) := by
  have e : dx f = fun x => fderiv ℝ f x (1,0) := by
    ext x
    exact dx_eq (hf.differentiable (by exact ne_of_gt (lt_of_lt_of_le (by simp) h)) x)
  rw [e]
  exact (hf.fderiv_right h).clm_apply contDiff_const

lemma contDiff_dy {m n : ℕ∞ω} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (dy f) := by
  have e : dy f = fun x => fderiv ℝ f x (0,1) := by
    ext x
    exact dy_eq (hf.differentiable (by exact ne_of_gt (lt_of_lt_of_le (by simp) h)) x)
  rw [e]
  exact (hf.fderiv_right h).clm_apply contDiff_const

lemma d2_sub {u v : Line} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    deriv (deriv (fun y => u y - v y)) x = deriv (deriv u) x - deriv (deriv v) x := by
  have h : deriv (fun y => u y - v y) =ᶠ[𝓝 x] (deriv u - deriv v) := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with y hy hz
    exact deriv_fun_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [h.deriv_eq]
  exact deriv_sub
    (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num))
    (((hv.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num))

lemma cdx {n : ℕ∞ω} (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun s => f (s,p.2)) p.1 :=
  hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

lemma cdy' {n : ℕ∞ω} (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun z => f (p.1,z)) p.2 :=
  hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma lap_sub (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    lap (f - g) p = lap f p - lap g p := by
  have h₁ : dx (dx (f-g)) p = dx (dx f) p - dx (dx g) p := d2_sub (cdx hf) (cdx hg)
  have h₂ : dy (dy (f-g)) p = dy (dy f) p - dy (dy g) p := d2_sub (cdy' hf) (cdy' hg)
  simp only [lap, Pi.add_apply, h₁, h₂]
  ring

@[simp] lemma dx_smul (a : ℝ) (f : Field) : dx (a • f) = a • dx f := by
  funext x
  exact deriv_const_mul_field (v := fun s => f (s,x.2)) a

@[simp] lemma dy_smul (a : ℝ) (f : Field) : dy (a • f) = a • dy f := by
  funext x
  exact deriv_const_mul_field (v := fun t => f (x.1,t)) a

@[simp] lemma lap_smul (a : ℝ) (f : Field) : lap (a • f) = a • lap f := by
  simp only [lap, dx_smul, dy_smul, smul_add]

@[simp] lemma lap_neg (f : Field) : lap (-f) = -lap f := by
  simpa using lap_smul (-1) f

lemma lap_add (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    lap (f + g) p = lap f p + lap g p := by
  simpa using lap_sub (g := -g) hf hg.neg

@[simp] lemma dx_line (v : Line) : dx (liftLine v) = liftLine (deriv v) := rfl
@[simp] lemma dy_line (v : Line) : dy (liftLine v) = 0 := by
  funext x
  simp [dy,liftLine]

@[simp] lemma dy_zero : dy 0 = 0 := by
  funext x
  simp [dy]

@[simp] lemma dx_zero : dx 0 = 0 := by
  funext x
  simp [dx]

@[simp] lemma lap_line (v : Line) : lap (liftLine v) = liftLine (deriv (deriv v)) := by
  simp [lap]

lemma contDiff_line {n : ℕ∞ω} {v : Line} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (liftLine v) := hv.comp contDiff_fst

end Tangential
