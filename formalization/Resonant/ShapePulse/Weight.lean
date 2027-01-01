module
public import Resonant.ShapePulse.Slice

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

lemma Fast.weight (hf : Fast I F) (hk : K ⊆ I) (hc : IsCompact K) (n : ℕ) (hb : 0 < b) :
    ∃ C > 0, ∀ ρ ∈ K, ∀ x z, (1+|z|)^n * |F (ρ,x) z| ≤ C * Real.exp (-(b*|z|)) := by
  obtain ⟨C,hC,h⟩ := hf K hk hc (b+1) (by positivity)
  refine ⟨C*(Real.exp 1 * n.factorial),by positivity,fun ρ hr x z => ?_⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (h ρ hr x z) (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Falloff.absorb n b z) hC.le

namespace Light

lemma zero (I : Set ℝ) : Light I 0 :=
  ⟨Pulse.zero I, fun _ _ _ _ _ => ⟨1,one_pos,fun _ _ _ _ => by simp [(Real.exp_pos _).le]⟩⟩

lemma sub (hf : Light I F) (hg : Light I G) (ho : IsOpen I) : Light I (F-G) := by
  refine ⟨hf.toPulse.sub hg.toPulse ho,fun K hk hc b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast K hk hc b hb
  obtain ⟨D,hD,h'⟩ := hg.fast K hk hc b hb
  refine ⟨C+D,by positivity,fun ρ hr x z => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h ρ hr x z) (h' ρ hr x z))

lemma mul (hf : Light I F) (hg : Growing I m₀ G) (ho : IsOpen I) : Light I (F*G) := by
  refine ⟨hf.toPulse.mul hg ho,fun K hk hc b hb => ?_⟩
  obtain ⟨D,hD,hg'⟩ := (hg.mono (show m₀ ≤ (m₀.toNat:ℤ) by omega)).value hk hc
  obtain ⟨C,hC,h⟩ := hf.fast.weight hk hc m₀.toNat hb
  refine ⟨D*C,by positivity,fun ρ hr x z => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (hg' ρ hr z x) (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ρ hr x z) hD.le

lemma scale (hf : Light I F) (ha : SmoothPeriodic I X) (ho : IsOpen I) :
    Light I (fun p z => X p.1 p.2 * F p z) := by
  have h := hf.mul (Growing.fixed ha) ho
  rw [mul_comm] at h
  exact h

lemma times (hf : Light I F) (ho : IsOpen I) : Light I (fun p z => z * F p z) := by
  have h := hf.mul (Growing.monomial ho 1) ho
  rw [mul_comm] at h
  simpa only [pow_one,Pi.mul_def] using h

lemma congr (hf : Light I F) (ho : IsOpen I) (he : ∀ p ∈ Sector I, ∀ z, G p z = F p z) :
    Light I G := by
  refine ⟨⟨fun m => (hf.sym m).congr ho he⟩,fun K hk hc b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast K hk hc b hb
  refine ⟨C,hC,fun ρ hr x z => ?_⟩
  rw [he _ ⟨hk hr,trivial⟩]
  exact h ρ hr x z

end Light

end Corner.ShapePulse
