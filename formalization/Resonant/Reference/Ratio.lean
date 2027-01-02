module
public import Resonant.Reference.Distance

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

open Outside Physical
variable {T : Collar d} {D : Set (E N)} {W : Coeff N} {l : ℕ}


def radial (d : Data N) (y : E N) (r : ℝ) :=
  fderiv ℝ d.q (d.atR y r) (d.normal y)

def ratio (T : Collar d) (x : E N) :=
  ∫ t in (0:ℝ)..1, radial d (T.π x) (t*T.ρ x)

lemma radial_smooth (hd : Geometry d) (hy : y ∈ d.surface) (ht : |t| < T.R) :
    ContDiffAt ℝ ∞ (Function.uncurry (radial d)) (y,t) := by
  have hx := (T.local_info _ (atR_mem hd hy ht)).1
  have h := (hd.gap_smooth _ (subset_closure hx)).fderiv_right (m := ∞) (by simp)
  exact (h.comp (f := fun z : E N × ℝ => d.atR z.1 z.2) (y,t) (atR_smooth hd hy t)).clm_apply
    ((Zoom.normal_inf hd hy).comp (f := Prod.fst) (y,t) contDiffAt_fst)

def cylinder (T : Collar d) := {z : E N × ℝ | z.1 ∈ region T ∧ |z.2 * T.ρ z.1| < T.R}

lemma cylinder_open (T : Collar d) : IsOpen (cylinder T) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hc : ContinuousAt (fun p : E N × ℝ => |p.2 * T.ρ p.1|) z :=
    (continuousAt_snd.mul ((coord_smooth T _ hz.1).continuousAt.comp continuousAt_fst)).abs
  exact (continuousAt_fst.eventually ((region_open T).eventually_mem hz.1)).and
    (hc.eventually (gt_mem_nhds hz.2))

lemma cylinder_mem (hx : x ∈ region T) (ht : t ∈ Icc (0:ℝ) 1) : (x,t) ∈ cylinder T := by
  refine ⟨hx,?_⟩
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (radius_lt hx)

lemma ratio_smooth (hd : Geometry d) (T : Collar d) : Smooth (region T) (ratio T) := by
  let g := fun z : E N × ℝ => radial d (T.π z.1) (z.2*T.ρ z.1)
  have hs : ContDiffOn ℝ ∞ g (cylinder T) := by
    intro z hz
    have hp := (T.local_info z.1 hz.1).2.2.1
    exact ((radial_smooth hd (foot_mem hz.1) hz.2).comp
      (f := fun p : E N × ℝ => (T.π p.1,p.2*T.ρ p.1)) z
      ((hp.comp (f := Prod.fst) z contDiffAt_fst).prodMk
        (contDiffAt_snd.mul ((coord_smooth T _ hz.1).comp
          (f := Prod.fst) z contDiffAt_fst)))).contDiffWithinAt
  let I := Icc (0:ℝ) 1
  have hi : Integrable (fun _ : I => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) I volume from continuous_const.integrableOn_Icc)
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (U := region T)
    hi continuous_subtype_val (cylinder_open T) hs (fun _ hx t => cylinder_mem hx t.2)
  have he : ContDiffOn ℝ ∞ (ratio T) (region T) := by
    apply hm.congr
    intro x _
    simp only [ratio,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc,one_smul]
    rfl
  exact fun _ hx => he.contDiffAt ((region_open T).mem_nhds hx)


lemma ratio_at (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) : ratio T y = d.κ y := by
  simp [ratio,(T.base hd hy).1,(T.base hd hy).2,radial,
    show d.atR y 0 = y by simp [Data.atR],normal_gap hd hy]

lemma ratio_mul (hd : Geometry d) (hx : x ∈ region T) : d.q x = ratio T x * T.ρ x := by
  let y := T.π x
  let r := T.ρ x
  have hy : y ∈ d.surface := foot_mem hx
  let g := fun t : ℝ => d.atR y (t*r)
  let f := fun t : ℝ => radial d y (t*r) * r
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : |t*r| < T.R :=
    (cylinder_mem hx (by simpa only [uIcc_of_le zero_le_one] using ht : t ∈ Icc (0:ℝ) 1)).2
  have he (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (d.q ∘ g) (f t) t := by
    have hg : HasDerivAt g (r • d.normal y) t := by
      simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const r).smul_const (d.normal y)).const_add y
    have hgt : g t ∈ d.closed := subset_closure (T.local_info _ (atR_mem hd hy (hs t ht))).1
    have hu := ((hd.gap_smooth _ hgt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hg
    rw [map_smul,smul_eq_mul,mul_comm] at hu
    exact hu
  have hi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (((radial_smooth hd hy (hs t ht)).continuousAt.comp
      (f := fun u => (y,u*r)) (continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const))).mul
        continuousAt_const).continuousWithinAt
  have h1 : g 1 = x := by
    simpa only [g,one_mul] using (T.local_info _ hx).2.2.2.2.1.symm
  have h0 : g 0 = y := by simp [g,Data.atR]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he hi
  rw [Function.comp_apply,Function.comp_apply,h1,h0,hy.2,sub_zero] at h
  rw [← h,ratio,← intervalIntegral.integral_mul_const]

lemma ratio_pos (hd : Geometry d) (T : Collar d) : Positive (region T) (ratio T) := by
  refine ⟨ratio_smooth hd T,fun x hx => ?_⟩
  rcases eq_or_ne (T.ρ x) 0 with he|he
  · have hy := (coord_zero hd hx).mp he
    rw [ratio_at hd T hy]
    exact hd.positive _ hy
  have hn : d.q x ≠ 0 := fun hz => he ((coord_zero hd hx).mpr
    ⟨subset_closure (T.local_info _ hx).1,hz⟩)
  have hi := (T.local_info _ hx).2.2.2.2.2.2.2
  have h := ratio_mul hd hx
  rcases lt_or_gt_of_ne he with hl|hl
  · have hu : d.q x < 0 := lt_of_le_of_ne (not_lt.mp (mt hi.mpr hl.not_gt)) hn
    exact pos_of_mul_neg_left (h ▸ hu) hl.le
  exact pos_of_mul_pos_left (h ▸ hi.mp hl) hl.le

def cubeScale (T : Collar d) (x : E N) := (ratio T x)^(1/3:ℝ)

lemma scale_pos (hd : Geometry d) (T : Collar d) : Positive (region T) (cubeScale T) :=
  ⟨fun x hx => ((ratio_pos hd T).1 x hx).rpow_const_of_ne (ratio_pos hd T |>.2 _ hx).ne',
    fun _ hx => Real.rpow_pos_of_pos ((ratio_pos hd T).2 _ hx) _⟩

lemma scale_cube (hd : Geometry d) (hx : x ∈ region T) : cubeScale T x ^ 3 = ratio T x := by
  rw [cubeScale,← Real.rpow_mul_natCast ((ratio_pos hd T).2 _ hx).le]
  norm_num

end Corner.RefBuild
