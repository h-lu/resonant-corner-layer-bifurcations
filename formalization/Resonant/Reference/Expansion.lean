module
public import Resonant.Reference.InnerError
public import Resonant.Reference.TraceRead

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

def physicalJet (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) (l : ℕ) :
    TraceFn N := fun z => jetError d f (central T W) l z.1 z.2.1 z.2.2

lemma Tube.physicalJet_eq (hw : Tube v d D T W) (hd : Geometry d)
    (hy : y ∈ d.surface) (hh : 0 < h) (hs : |h*s| < T.R) (hl : l ≤ k) (f : Family N) :
    physicalJet d T W f l (h,y,s) = fastError d T W f l k (h,y,s) := by
  have he := hw.inner_trunc hd hy hs hh hl
  have ht : RefBuild.highTerms T W l k (h,y,s) =
      innerSum T.ρ W k h (d.atR y (h*s)) - trunc l h (value (central T W) y s) := by
    rw [he]
    simp only [RefBuild.highTerms,Pi.add_apply,Pi.mul_apply,Finset.sum_apply]
    rfl
  have hp : observe d .fast (divTail d T W f k) (h,y,s) =
      h⁻¹ * (f h (d.atR y (h*s)) - inside d T.ρ W k h (d.atR y (h*s))) := by
    change h^(-1:ℝ) * _ = _
    rw [Real.rpow_neg hh.le,Real.rpow_one]
    rfl
  rw [fastError,ht,hp]
  simp only [physicalJet,jetError,Corner.Z,inside,trunc,value]
  field_simp
  ring

lemma Tube.jet_reg (hw : Tube v d D T W) (hd : Geometry d) (hf : SmoothN d f) (l : ℕ) :
    TraceReg d .fast (physicalJet d T W f l) := by
  filter_upwards [hf,small] with h hf hh y hy s hs
  have hx := place_band hd hy hs
  have hu := observe_smooth (f := f) (m := .fast) (h := h) (s := s) hd hy (hf.2 _ hx.1)
  have hp := (hd.mean_smooth _ hx.1).comp (f := Prod.snd ∘ place d .fast)
    (h,y,s) (place_reg hd hy h s .fast).snd
  have hz := (contDiffAt_const (c := (2:ℝ)) |>.mul (hu.sub hp)).div contDiffAt_fst hh.1.ne'
  refine hz.sub (contDiffAt_const.mul (ContDiffAt.sum (f := fun i (z : Coord N) =>
      z.1^i * central T W i z.2.1 z.2.2) ?_))
  intro i _
  exact (contDiffAt_fst.pow _).mul
    ((hw.central_smooth hd i hy s).comp (f := Prod.snd) (h,y,s) contDiffAt_snd)

lemma Tube.jet_congr (hw : Tube v d D T W) (hd : Geometry d) (hl : l ≤ k) (f : Family N) :
    OnTrace d .fast fun z => overPoint (physicalJet d T W f l) z.2.1 =ᶠ[𝓝 (z.1,z.2.2)]
      overPoint (fastError d T W f l k) z.2.1 := by
  filter_upwards [small] with h hh y hy s hs
  have hr : |h*s| < T.R := hs.1.trans_lt T.radius
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hh.1),
    (continuousAt_fst.mul continuousAt_snd).abs.eventually (gt_mem_nhds hr)] with z hz ht
  exact hw.physicalJet_eq hd hy hz ht hl f


lemma Preliminary.expansion (hf : Preliminary d T W f) (hd : Geometry d)
    (hD : Label d D) (hw : Tube v d D T W) :
    Expansion v d D f (central T W) := by
  refine ⟨fun _ hy => hw.central_lead hd hD hy,fun i _ hy => hw.central_smooth hd i hy,
    hw.central_bound hd,?_⟩
  intro l i j k
  obtain ⟨C,hC,hb⟩ := (hf.fastError hd hw l (j+k+i)).expansion (j := j) (k := k) (i := i)
    hd (hw.jet_reg hd hf.smooth l) (hw.jet_congr hd (Nat.le_add_right ..) f)
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), Real.sqrt h < d.r₀ := by
    have hh : Real.sqrt 0 < d.r₀ := by simpa using hd.tube.1
    exact ((Real.continuous_sqrt.continuousAt).eventually
      (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  refine ⟨C*2^(l+2),by positivity,?_⟩
  filter_upwards [hb,ht,small] with h hb ht hh y hy s hs
  have hv : valid d .fast h s := ⟨hs.trans ht.le,trivial⟩
  refine (hb s hv y hy).trans ?_
  rw [rate_formula,abs_of_pos (by have := hh.1; positivity)]
  calc
    _ ≤ C * (h^(l+1) * (2 * Real.sqrt (1+s^2))^(l+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (br_le s) _) (pow_nonneg hh.1.le _)) hC.le
    _ = _ := by rw [mul_pow]; ring

end Corner.RefBuild
