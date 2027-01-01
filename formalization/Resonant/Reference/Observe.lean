module
public import Resonant.Reference.TracePull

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

def coordStep (d : Data N) (m : Mode) (o : Letter N) (i : Fin N) : TraceFn N :=
  (fun z => moved d m o z i) ∘ slowVar m

lemma place_band (hd : Geometry d) (hy : y ∈ d.surface) (hs : valid d m h s) :
    (place d m (h,y,s)).2 ∈ band d := by
  obtain ⟨T⟩ := collar hd
  exact at_band hd T hy hs.1

lemma observe_near (hd : Geometry d) (hf : Nice (band d) f) (m : Mode) (o : Letter N) :
    TraceNear d m (stepD m o (observe d m f))
      ((fun z => scales o * observe d m (actD none f) z) +
        ∑ i : Fin N, coordStep d m o i * observe d m (actD (some i) f)) := by
  filter_upwards [small,hf] with h hh hf y hy s hs
  have ht : ContDiffAt ℝ ∞ (joint f) (place d m (h,y,s)) := hf _ (place_band hd hy hs)
  have hp := position_reg hd (slowVar_mem hh hy hs)
  filter_upwards [(slowVar_smooth m (h,y,s)).continuousAt.eventually
      ((hp.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)),
    (place_reg hd hy h s m).continuousAt.eventually
      ((ht.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with z hp ht
  have ha := hp.differentiableAt one_ne_zero
  have hb := ht.differentiableAt one_ne_zero
  have hc : DifferentiableAt ℝ (place d m) z :=
    differentiableAt_fst.prodMk (ha.comp _ ((slowVar_smooth _ _).differentiableAt (by simp)))
  rw [stepD,observe,fderiv_comp _ hb hc,ContinuousLinearMap.comp_apply,place_diff ha]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  exact joint_partial (f := f) (h := z.1) (x := (place d m z).2) hb (scales o) _

def rateT (b : ℝ) := fun (h _ : ℝ) => h^b

lemma Est.observe (hf : Est (band d) expo a f) (hd : Geometry d) (m : Mode)
    (ha : b + n * expo ≤ a) :
    Run d m (rateT b) n (RefBuild.observe d m f) := by
  induction n generalizing a f with
  | zero =>
    have hb : b ≤ a := by simpa only [Nat.cast_zero,zero_mul,add_zero] using ha
    obtain ⟨C,hC,hg⟩ := (hf.lower hb).size
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [hf.smooth] with h ht y hy s hs
      exact observe_smooth hd hy (ht _ (place_band hd hy hs))
    filter_upwards [hg] with h ht y hy s hs
    exact (ht _ (place_band hd hy hs)).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ha
    have ht (o : Option (Fin N)) :
        Run d m (rateT b) n (RefBuild.observe d m (actD o f)) := by
      apply ih (hf.act o)
      cases o <;> simp only [cost] <;> linarith [show 0 < expo by norm_num [expo]]
    refine ⟨ih hf (by linarith [show 0 < expo by norm_num [expo]]),fun o => ?_⟩
    have hc (i) : Run d m 1 n (coordStep d m o i) := run_coeff hd (moved_reg hd m o i) m n
    exact ((ht none).scale (scales o) |>.add
      (run_sum (S := Finset.univ) fun i _ => (hc i).unit_mul (ht (some i)))).congr
        (observe_near hd hf.smooth m o).symm

lemma Est.observe_pow (hf : Est (band d) expo a f) (hd : Geometry d) (m : Mode)
    (ha : (i:ℝ) + n * expo ≤ a) :
    Run d m (fun h _ => h^i) n (RefBuild.observe d m f) := by
  have ht := hf.observe hd m ha
  rw [show rateT (i:ℝ) = fun (h _ : ℝ) => h^i by ext; simp only [rateT,Real.rpow_natCast]] at ht
  exact ht

end Corner.RefBuild
