module
public import Resonant.SeedSeries.Filtration

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

open Velocity

lemma Vanish.bound (hy : Vanish O m Y) (hk : IsCompact K) (hs : K ⊆ O) :
    ∃ P, Major P ∧ ∀ x ∈ K, ∀ s, |Y x s| ≤ |rho x|^m * P s := by
  induction hy with
  | zero => exact ⟨_,Major.const le_rfl,fun _ _ _ => by simp⟩
  | @atom p f _ hp hf =>
    obtain ⟨q,hq,rfl⟩ := hp
    have hc : ContinuousOn q K := fun _ hx => (hq _ (hs hx)).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
    refine ⟨_,(Major.const (abs_nonneg C)).mul (Major.abs hf.reg.continuous hf.poly),
      fun x hx s => ?_⟩
    have ht : |q x| ≤ |C| := (hC x hx).trans (le_abs_self _)
    simp only [tensor,Pi.smul_apply,smul_eq_mul,term_val,abs_mul,abs_pow,mul_assoc]
    gcongr
  | add _ _ hi hj =>
    obtain ⟨P,hP,hp⟩ := hi
    obtain ⟨Q,hQ,hq⟩ := hj
    refine ⟨_,hP.add hQ,fun x hx s => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x hx s) (hq x hx s))
  | congr _ he hi =>
    obtain ⟨P,hP,hp⟩ := hi
    exact ⟨P,hP,fun x hx s => by rw [he (hs hx)]; exact hp x hx s⟩

lemma Vanish.limit (hy : Vanish O (m+1) Y) (ho : Patch O) (hN : 3 ≤ N) (s : ℝ) :
    Tendsto (fun t : ℝ => Y ((1+t) • pole N) s / t^m) (𝓝[>] 0) (𝓝 0) := by
  have hp := Harmonic.pole_mem (N := N) (by omega)
  have hc : Continuous (fun t : ℝ => (1+t) • pole N) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1+t) • pole N) (𝓝[>] 0) (𝓝 (pole N)) := by
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  induction hy with
  | zero => simp
  | @atom p f _ hp' hf =>
    obtain ⟨q,hq,rfl⟩ := hp'
    have hq' := (hq _ (ho.center hp)).continuousAt.tendsto.comp ht
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh := (h₀.mul hq').mul_const (f s)
    rw [zero_mul,zero_mul] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    change 0 < t at h
    simp only [Function.comp_apply,tensor,Pi.smul_apply,smul_eq_mul,term_val,rho,norm_smul,
      unit_iff.mp hp,mul_one,Real.norm_of_nonneg (by positivity : 0 ≤ 1+t),add_sub_cancel_left]
    field_simp
    ring
  | add _ _ hi hj =>
    simpa only [Pi.add_apply,add_div,add_zero] using! hi.add hj
  | congr _ he hi =>
    exact hi.congr' ((ht.eventually (ho.isOpen.mem_nhds (ho.center hp))).mono
      fun _ h => by simp only [he h])

end Corner.SeedSeries
