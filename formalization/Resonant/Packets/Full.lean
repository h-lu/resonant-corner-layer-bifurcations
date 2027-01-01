module
public import Resonant.Packets.Pairing

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

lemma metric_symm (ξ η : Coeff S r) :
    dot ξ (metric S η) = dot η (metric S ξ) := by
  rw [dot_comm η]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Complex.re
  apply tsum_congr
  intro m
  exact (base_pair (ξ i m) (η i m)).trans (dual_pair' _ _).symm

lemma metric_sub (ξ η : Coeff S r) : metric S (ξ-η) = metric S ξ - metric S η := by
  funext i m
  simp [metric]

lemma metric_scale (ξ : Coeff S r) (a : ℝ) :
    metric S (coeffScale a ξ) = coeffScale a (metric S ξ) := by
  funext i m
  simp only [metric,coeffScale,Pi.smul_apply,map_smul]

lemma base_norm (u : graph S.A) : (⟪u,base S u⟫_ℂ).re = ‖J S.A u‖^2 := by
  rw [base_pair,inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J S.A u)]
  change ((‖J S.A u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

lemma metric_pos (hξ : Sparse ξ) (hn : ξ ≠ 0) : 0 < dot ξ (metric S ξ) := by
  by_contra! hb
  apply hn
  funext i m
  have hh := (hξ.nonneg (metric S ξ) (fun j k => by rw [metric,base_norm]; positivity) i m).trans hb
  rw [metric,base_norm] at hh
  apply J_injective S.L S.A
  change J S.A (ξ i m) = J S.A 0
  rw [map_zero]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J S.A (ξ i m))])

lemma aggregate {F G : Fin r → ℤ → ℂ} (he : ∀ i m, (period:ℂ)*F i m = G i m) :
    period * (∑ i, (∑' m, F i m).re) = ∑ i, (∑' m, G i m).re := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← he,tsum_mul_left]
  simp

lemma full_pair (S : Scale) (hY : realDomain M Y) (hW : realDomain M W₀) :
    period * fullPair Y W₀ = dot (code S Y) (metric S (code S W₀)) := by
  apply aggregate
  intro i m
  exact ((coded S hY i m).val.scalar (coded S hW i m).val).symm.trans (base_pair _ _).symm

lemma full_symm (S : Scale) (hY : realDomain M Y) (hW : realDomain M W₀) :
    fullPair Y W₀ = fullPair W₀ Y := by
  apply mul_left_cancel₀ positive.ne'
  rw [full_pair S hY hW,full_pair S hW hY,metric_symm]

namespace System

variable (P : System v M h) {ξ η ζ : Coeff P.S r}

lemma op_symm (ξ η : Coeff P.S r) :
    dot ξ (P.operate η) = dot η (P.operate ξ) := by
  rw [dot_comm η]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (tsum_congr fun m => ((P.mode i m).symm _ _).symm)

lemma op_sub (ξ η : Coeff P.S r) : P.operate (ξ-η) = P.operate ξ - P.operate η := by
  funext i m
  simp [operate]

lemma op_scale (ξ : Coeff P.S r) (a : ℝ) :
    P.operate (coeffScale a ξ) = coeffScale a (P.operate ξ) := by
  funext i m
  simp only [operate,coeffScale,Pi.smul_apply,map_smul]

lemma full_form (hY : realDomain M Y) (hW : realDomain M W₀) :
    period * fullForm v M h Y W₀ = dot (code P.S Y) (P.operate (code P.S W₀)) := by
  apply aggregate
  intro i m
  exact P.form i m (coded P.S hY i m) (coded P.S hW i m)

include P in
lemma form_symm (hY : realDomain M Y) (hW : realDomain M W₀) :
    fullForm v M h Y W₀ = fullForm v M h W₀ Y := by
  apply mul_left_cancel₀ positive.ne'
  rw [P.full_form hY hW,P.full_form hW hY,P.op_symm]

lemma full_eigen (hY : realDomain M Y) (hW : realDomain M W₀) (he : P.Eigen a (code P.S Y)) :
    fullForm v M h W₀ Y = a * fullPair W₀ Y := by
  apply mul_left_cancel₀ positive.ne'
  rw [P.full_form hW hY,mul_left_comm,full_pair P.S hW hY,he,dot_scale]

lemma test_eigen (hY : realDomain M Y)
    (ht : ∀ w, RealPacket M w → fullForm v M h (packetJet w) Y = a * fullPair (packetJet w) Y) :
    P.Eigen a (code P.S Y) := by
  refine sub_eq_zero.mp (detect ((P.real_operate (real_code P.S hY)).sub
    ((real_code P.S hY).metric.scale a)) (fun w hw => ?_))
  rw [(sparse_fields P.S hw).dot_sub,dot_scale]
  unfold fields
  rw [← P.full_form (embedded hw) hY,← full_pair P.S (embedded hw) hY,ht w hw,mul_left_comm,
    sub_self]

include P in
lemma mode_full (hu : MMode v M h a u) : FullMode v M h a (packetJet u) :=
  ⟨embedded hu.1,hu.2.1,fun _ hW =>
    P.full_eigen (embedded hu.1) hW (P.test_eigen (embedded hu.1) hu.2.2)⟩

end System


end Corner.Packets
