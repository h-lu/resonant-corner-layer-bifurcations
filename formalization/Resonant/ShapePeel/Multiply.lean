module
public import Resonant.ShapePeel.Source

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}

def conv (A E : ℕ → Profile) (n : ℕ) := ∑ i ∈ Finset.range (n+1), A i * E (n-i)

lemma conv_zero (A E : ℕ → Profile) : conv A E 0 = A 0 * E 0 := by simp [conv]

lemma conv_succ (A E : ℕ → Profile) (n : ℕ) :
    conv A E (n+1) = A 0 * E (n+1) + conv (fun i => A (i+1)) E n := by
  unfold conv
  rw [Finset.sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

lemma sample_mul (A E : ℕ → Profile) (n : ℕ) :
    sample (conv A E) (n+1) = read (A 0) * sample E (n+1) +
      step * sample (conv (fun i => A (i+1)) E) n := by
  induction n with
  | zero =>
    rw [sample_more,sample_more E,sample_zero,sample_zero,sample_zero,conv_zero]
    ext; simp [ShapePotential.read]
  | succ n ih =>
    rw [sample_more,ih,sample_more E (n+1),sample_more (conv _ E),conv_succ]
    ext; simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,ShapePotential.read,pow_succ]
    ring

def peel (R : ShapeOrder.Family) (A : ℕ → Profile) := (R - read (A 0)) / step

lemma decompose (R : ShapeOrder.Family) (A : ℕ → Profile) (hh : 0 < q.2) (p : Plane) :
    R q p = read (A 0) q p + q.2 * peel R A q p := by
  simp only [peel,Pi.div_apply,Pi.sub_apply,step,mul_div_cancel₀ _ hh.ne',add_sub_cancel]

lemma Source.next (hr : Source I R A) :
    Source I (peel R A) (fun i => A (i+1)) := by
  refine ⟨fun i => hr.reg _,fun K d n => ?_⟩
  obtain ⟨k,C,hC,hb⟩ := hr.rem d (n+1)
  refine ⟨k,C,hC,?_⟩
  filter_upwards [hb,pos K] with y hy hh
  rw [sample_tail,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,Pi.mul_apply,
    Pi.mul_apply,step,decompose R A hh,pow_succ'] at hy
  apply le_of_mul_le_mul_left _ hh
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]
  convert hy using 1
  · simp only [Pi.sub_apply]; ring_nf
  · ring

lemma Source.mul (hr : Source I R A) (ht : Source I T E) (ho : IsOpen I) :
    Source I (R*T) (conv A E) := by
  constructor
  · intro n
    induction n generalizing A R with
    | zero => rw [conv_zero]; exact (hr.reg _).mul (ht.reg _) ho
    | succ n ih =>
      rw [conv_succ]
      exact ((hr.reg _).mul (ht.reg _) ho).add (ih hr.next) ho
  intro K d n
  induction n generalizing A R with
  | zero =>
    rw [sample_zero,sub_zero]
    exact (hr.size d).mul (ht.size d)
  | succ n ih =>
    have h₁ := ((hr.reg 0).size d).mul (ht.rem d (n+1))
    have h₂ := (step_size K).mul (ih hr.next)
    rw [zero_add] at h₁
    rw [add_comm 1] at h₂
    rw [sample_mul]
    apply (h₁.add h₂).congr
    filter_upwards [pos K] with y hh
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,step]
    rw [decompose R A hh]
    ring

end Corner.ShapePeel
