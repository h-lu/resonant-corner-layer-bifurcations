module
public import Resonant.Drift.Center

@[expose] public noncomputable section
namespace Corner.Drift
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}
open Slow
variable {V₀ : Family N}

def diffCoeff (W : Coeff N) (i : ℕ) :=
  coeff (fun _ : E N => (i:ℝ)+1) * W i - time (E N) * rd (W i) 1

def speedCoeff (W : Coeff N) (i : ℕ) :=
  coeff (fun _ : E N => (2:ℝ)) * (diffCoeff W i - coeff (fun _ => (3:ℝ)) * W i)

lemma growth (hw : RefBuild.Tube v d D T W) (i : ℕ) :
    Both (region T) (idx i) (speedCoeff W i) := by
  have ho := region_open T
  have h₀ := Inner.bound hw i
  have h₁ : Both (region T) 1 (time (E N)) := fun _ hσ => time_bound ho hσ
  have he : Both (region T) (idx i) (diffCoeff W i) :=
    (h₀.by_coeff (p := fun _ => (i:ℝ)+1) (fun _ _ => contDiffAt_const) ho).minus
      ((h₁.mul (h₀.line 1) ho).mono (by simp)) ho
  exact (he.minus (h₀.by_coeff (fun _ _ => contDiffAt_const) ho) ho).by_coeff
    (fun _ _ => contDiffAt_const) ho

lemma term (hw : Reg O (W i)) (hx : x ∈ O) (hh : 0 < h) :
    HasDerivAt (fun t => t^(i+1)*sample f t (W i) x) (h^i*sample f h (diffCoeff W i) x) h := by
  have hf := (hasDerivAt_const h (f x)).div (hasDerivAt_id' h) hh.ne'
  have hu := ((hw.slice hx).differentiable (by simp) (f x/h)).hasDerivAt.comp h hf
  refine (((hasDerivAt_id' h).pow (i+1)).mul hu).congr_deriv ?_
  simp only [sample,diffCoeff,Pi.mul_apply,Pi.sub_apply,coeff,time,rd,iteratedDeriv_one,
    Function.comp_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

lemma inside_deriv (hw : RefBuild.Tube v d D T W) (hx : x ∈ region T)
    (hh : 0 < h) (n : ℕ) :
    HasDerivAt (fun t => inside d T.ρ W n t x) (innerSum T.ρ (diffCoeff W) n h x) h := by
  have ht := HasDerivAt.fun_sum (u := Finset.range (n+1))
    (A := fun i t => t^(i+1)*sample T.ρ t (W i) x)
    (A' := fun i => h^i*sample T.ρ h (diffCoeff W i) x)
    (fun i _ => term (Inner.bound hw i).reg hx hh)
  refine (ht.const_add (d.p x)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [inside,innerSum,trunc,RefBuild.value,Finset.mul_sum,sample,pow_succ',mul_assoc]



lemma speed_sum (T : Collar d) (W : Coeff N) (n : ℕ) (h : ℝ) (x : E N) :
    innerSum T.ρ (speedCoeff W) n h x =
    2*innerSum T.ρ (diffCoeff W) n h x - 3*(2*innerSum T.ρ W n h x) := by
  simp only [innerSum,trunc,RefBuild.value,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [speedCoeff,Pi.mul_apply,Pi.sub_apply,coeff]
  ring

lemma speed_error (hw : RefBuild.Tube v d D T W) (hx : x ∈ region T)
    (hh : 0 < h) (n : ℕ) (hu : DifferentiableAt ℝ (fun t => U t x) h) :
    rate d U h x - innerSum T.ρ (speedCoeff W) n h x =
      2*logs 1 (U - inside d T.ρ W n) h x / h -
        3*(Z d U h x - 2*innerSum T.ρ W n h x) := by
  have ht := inside_deriv hw hx hh n
  rw [expression d hh hu,speed_sum,logs]
  simp only [Pi.sub_apply]
  rw [log_one (hu.hasDerivAt.fun_sub ht).differentiableAt,log_one hu,(hu.hasDerivAt.fun_sub ht).deriv]
  field_simp
  ring

theorem series (hw : RefBuild.Tube v d D T W) (hp : Preliminary d T W V) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ RefBuild.band d,
      |rate d V h x - innerSum T.ρ (speedCoeff W) n h x| ≤ C*h^(n+1) := by
  obtain ⟨C,hC,hb⟩ := ((hp.inner n).logs 1).size
  obtain ⟨a,ha,he⟩ := series_potential hp n
  refine ⟨2*C+3*a,by positivity,?_⟩
  filter_upwards [hb,he,small,hp.smooth] with h hh hi ht hu x hx
  have h₀ := ht.1
  have hs := (at_h (f := V) (hu.2 _ hx.1)).differentiableAt (by simp)
  rw [speed_error hw (band_region T hx) h₀ n hs,add_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos h₀,abs_of_pos zero_lt_two,div_le_iff₀ h₀]
    apply le_trans (mul_le_mul_of_nonneg_left (hh x hx) zero_le_two)
    rw [show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_succ _ (n+1)]
    exact le_of_eq (by ring)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi x hx) (by norm_num)


end Corner.Drift
