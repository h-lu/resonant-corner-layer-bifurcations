module
public import Resonant.FibreVolume.Split

@[expose] public noncomputable section
namespace Corner.FibreVolume
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
open Rotation (big small pack)
variable {N : ℕ} {H : Field N} {δ : Data N} {b₁ : Field (k+1)} {b₂ : Field (k+1+j)}

def area (j : ℕ) := ((j+1:ℕ):ℝ) * omega (j+1)

lemma positive (j : ℕ) : 0 < area j :=
  mul_pos (by positivity) (Outside.omega_pos _)

lemma orbit (j : ℕ) (f : Line) :
    (∫ y : E (j+1), f ‖y‖) = area j * ∫ t in Ioi (0:ℝ), t^j * f t := by
  have he : Module.finrank ℝ (E (j+1)) = j+1 := by simp [E]
  rw [integral_fun_norm_addHaar,he,nsmul_eq_mul,smul_eq_mul,area,mul_assoc]
  simp [omega]

lemma polar (hf : ∀ a, tau a ≤ 0 → p a = 0)
    (hi : Integrable (p ∘ quotient (k+1) j))
    (hs : Integrable (fun a => tau a ^ j * p a)) :
    (∫ x, p (quotient (k+1) j x)) = area j * ∫ a, tau a^j * p a := by
  erw [fubini (big k j) hi,fubini (small k) hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have he : (fun v => p (quotient (k+1) j ((big k j).join u v))) =
      (fun v => p (pack k u ‖v‖)) := by
    funext v
    rw [Rotation.view,Axes.left,Axes.right]
  dsimp only [Function.comp_apply]
  erw [he,orbit j (fun t => p (pack k u t)),line (fun v => tau ((small k).join u v)^j *
    p ((small k).join u v))]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  change _ = tau (pack k u t)^j * p (pack k u t)
  rw [Rotation.pack_tau]
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
  rw [indicator_of_notMem (fun h => ht h),
    hf _ (by rw [Rotation.pack_tau]; exact le_of_not_gt ht),mul_zero]

end Corner.FibreVolume
