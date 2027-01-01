module
public import Resonant.ShapeCut.Scale
public import Resonant.Falloff.Partial

@[expose] public noncomputable section
namespace Corner.ShapePulse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open NormalODE ShapeODE
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ σ D : ℝ} {l k m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {f g : Line} {X Y : ℝ → Line} {m₀ m₁ : ℤ}

def Fast (I : Set ℝ) (F : Profile) : Prop :=
  ∀ K ⊆ I, IsCompact K → ∀ b > (0:ℝ), ∃ C > 0, ∀ ρ ∈ K, ∀ x z,
    |F (ρ,x) z| ≤ C * Real.exp (-(b*|z|))

structure Pulse (I : Set ℝ) (F : Profile) : Prop where
  sym : ∀ m : ℤ, Growing I m F

structure Light (I : Set ℝ) (F : Profile) : Prop extends Pulse I F where
  fast : Fast I F

def fiber (F : Profile) (ρ : ℝ) := fun x => F (ρ,x)
def ground (v : Normal) : Profile := fun _ => v.φ

lemma base (hv : Calibrated v) (I : Set ℝ) : Light I (ground v) := by
  refine ⟨⟨fun m => ⟨fun _ hσ => tail_symbol _ hv.smooth hσ hv.tail
    (Eventually.of_forall fun _ => rfl) m,fun _ _ _ => rfl⟩⟩,fun K _ _ b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hv.tail.value.bound hv.smooth.continuous b hb
  exact ⟨C,hC,fun _ _ _ => h⟩

namespace Pulse

lemma schwartz (hf : Pulse I F) : NormalODE.Schwartz (Sector I) F :=
  fun m => (hf.sym m).both

lemma zero (I : Set ℝ) : Pulse I 0 := ⟨Growing.zero I⟩

lemma sub (hf : Pulse I F) (hg : Pulse I G) (ho : IsOpen I) : Pulse I (F-G) :=
  ⟨fun m => (hf.sym m).sub (hg.sym m) ho⟩

lemma mul (hf : Pulse I F) (hg : Growing I m₀ G) (ho : IsOpen I) : Pulse I (F*G) :=
  ⟨fun m => by simpa only [sub_add_cancel] using (hf.sym (m-m₀)).mul hg ho⟩

lemma scale (hf : Pulse I F) (ha : SmoothPeriodic I X) (ho : IsOpen I) :
    Pulse I (fun p z => X p.1 p.2 * F p z) :=
  ⟨fun m => by
    have h := (Growing.fixed ha).mul (hf.sym m) ho
    rw [zero_add] at h
    exact h⟩

lemma deriv (hf : Pulse I F) (i : ℕ) : Pulse I (rd F i) :=
  ⟨fun m => by simpa only [add_sub_cancel_right] using (hf.sym (m+i)).normal i⟩

lemma direction (hf : Pulse I F) (ho : IsOpen I) (e : Plane) : Pulse I (pd F e) :=
  ⟨fun m => (hf.sym m).direction ho e⟩

lemma value (hf : Pulse I F) (hk : K ⊆ I) (hc : IsCompact K) (j : ℕ) :
    ∃ C > 0, ∀ ρ ∈ K, ∀ z x, (1+|z|)^j * |F (ρ,x) z| ≤ C := by
  obtain ⟨C,hC,h⟩ := (hf.sym (-(j:ℤ))).both.bound.weight
    (show K ×ˢ Icc 0 period ⊆ Sector I from prod_mono hk (subset_univ _)) (hc.prod isCompact_Icc)
  refine ⟨C,hC,fun ρ hr z x => ?_⟩
  obtain ⟨t,ht,he⟩ := (((hf.sym 0).smooth_at z ρ (hk hr)).1.exists_mem_Ico Curve.period_pos x 0)
  rw [zero_add] at ht
  change F (ρ,x) z = F (ρ,t) z at he
  rw [he,← le_div_iff₀' (by positivity),div_eq_mul_inv,← zpow_natCast,← zpow_neg]
  exact h (ρ,t) ⟨hr,Ico_subset_Icc_self ht⟩ z

theorem estimate (hf : Pulse I F) (ho : IsOpen I) (hk : K ⊆ I) (hc : IsCompact K) (i j : ℕ) :
    ∃ C > 0, ∀ ρ ∈ K, ∀ z x, (1+|z|)^j * ‖iteratedFDeriv ℝ i (joint F) (ρ,z,x)‖ ≤ C := by
  induction i generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero,joint,Real.norm_eq_abs] using hf.value hk hc j
  | succ i ih =>
    obtain ⟨A,hA,h₁⟩ := ih (F := shape F) (hf.direction ho (1,0))
    obtain ⟨B,hB,h₂⟩ := ih (hf.deriv 1)
    obtain ⟨C,hC,h₃⟩ := ih (F := tangent F) (hf.direction ho (0,1))
    let D := ‖one‖*A + ‖two‖*B + ‖three‖*C
    refine ⟨D+1,by unfold D; positivity,fun ρ hr z x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (split_bound (hf.sym 0) ho (hk hr) x z i) (by positivity)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one : D ≤ D+1)
    rw [mul_add,mul_add,mul_left_comm _ ‖one‖,mul_left_comm _ ‖two‖,mul_left_comm _ ‖three‖]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h₁ ρ hr z x) (norm_nonneg one))
      (mul_le_mul_of_nonneg_left (h₂ ρ hr z x) (norm_nonneg two)))
      (mul_le_mul_of_nonneg_left (h₃ ρ hr z x) (norm_nonneg three))
end Pulse

end Corner.ShapePulse
