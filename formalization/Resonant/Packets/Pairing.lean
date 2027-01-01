module
public import Resonant.Packets.Operators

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

def Sparse (ξ : Coeff S r) := ∀ i, (Function.support (ξ i)).Finite

lemma sparse_fields (S : Scale) (hu : RealPacket M u) : Sparse (fields S u) := by
  intro i
  refine (hu i).1.subset fun m hm h => hm ?_
  change encode S (waveJet (u i m)) = _
  rw [h,jet_zero,encoded_zero]

lemma Sparse.sub (hξ : Sparse ξ) (hη : Sparse η) : Sparse (ξ-η) :=
  fun i => ((hξ i).union (hη i)).subset (Function.support_sub _ _)

lemma Sparse.metric (hξ : Sparse ξ) : Sparse (metric S ξ) :=
  fun i => (hξ i).subset fun m hm h => hm (by rw [Packets.metric,h,map_zero])

lemma Sparse.scale (hξ : Sparse ξ) (a : ℝ) : Sparse (coeffScale a ξ) :=
  fun i => (hξ i).subset fun m hm h => hm (by simp [coeffScale,h])

lemma System.sparse_operate (P : System v M h) {ξ : Coeff P.S r} (hξ : Sparse ξ) :
    Sparse (P.operate ξ) :=
  fun i => (hξ i).subset fun m hm h => hm (by rw [operate,h,map_zero])

def dot (ξ η : Coeff S r) := ∑ i, (∑' m, ⟪ξ i m,η i m⟫_ℂ).re

lemma Sparse.sum (hξ : Sparse ξ) (η : Coeff S r) (i : Fin r) :
    Summable (fun m => ⟪ξ i m,η i m⟫_ℂ) :=
  summable_on (hξ i) fun m hm => by rw [hm,inner_zero_left]

lemma dot_comm (ξ η : Coeff S r) : dot ξ η = dot η ξ := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.conj_re (∑' m, ⟪ξ i m,η i m⟫_ℂ),Complex.conj_tsum]
  exact congrArg Complex.re (tsum_congr fun m => inner_conj_symm (𝕜 := ℂ) (η i m) (ξ i m))

lemma dot_zero (ξ : Coeff S r) : dot ξ 0 = 0 := by simp [dot]

lemma dot_scale (ξ η : Coeff S r) (a : ℝ) : dot ξ (coeffScale a η) = a * dot ξ η := by
  simp only [dot,coeffScale,Pi.smul_apply,inner_scale_right,tsum_mul_left,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]

lemma dot_scale_left (ξ η : Coeff S r) (a : ℝ) : dot (coeffScale a ξ) η = a * dot ξ η := by
  rw [dot_comm,dot_scale,dot_comm]

lemma Sparse.dot_sub (hξ : Sparse ξ) (η ζ : Coeff S r) :
    dot ξ (η-ζ) = dot ξ η - dot ξ ζ := by
  simp only [dot,Pi.sub_apply,inner_sub_right,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hξ.sum _ _).tsum_sub (hξ.sum _ _),Complex.sub_re]

lemma dot_sub (ξ : Coeff S r) (hη : Sparse η) (hζ : Sparse ζ) :
    dot ξ (η-ζ) = dot ξ η - dot ξ ζ := by
  rw [dot_comm,dot_comm ξ η,dot_comm ξ ζ]
  simp only [dot,Pi.sub_apply,inner_sub_left,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hη.sum _ _).tsum_sub (hζ.sum _ _),Complex.sub_re]

lemma Sparse.nonneg (hξ : Sparse ξ) (η : Coeff S r)
    (hh : ∀ i m, 0 ≤ (⟪ξ i m,η i m⟫_ℂ).re) (i : Fin r) (m : ℤ) :
    (⟪ξ i m,η i m⟫_ℂ).re ≤ dot ξ η := by
  have h (i : Fin r) : 0 ≤ (∑' m, ⟪ξ i m,η i m⟫_ℂ).re := by
    rw [Complex.re_tsum (hξ.sum η i)]
    exact tsum_nonneg (hh i)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (∑' m, ⟪ξ i m,η i m⟫_ℂ).re)
    (fun i _ => h i) (Finset.mem_univ i))
  rw [Complex.re_tsum (hξ.sum η i)]
  exact (Complex.hasSum_re (hξ.sum η i).hasSum).summable.le_tsum m (fun k _ => hh i k)



lemma re_norm (u : graph S.A) : (⟪u,u⟫_ℂ).re = ‖u‖^2 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u]
  change ((‖u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

lemma Sparse.definite (hξ : Sparse ξ) (he : dot ξ ξ = 0) : ξ = 0 := by
  funext i m
  have hh := hξ.nonneg ξ (fun i m => by rw [re_norm]; positivity) i m
  rw [he,re_norm] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ i m)])

lemma balance_positive (S : Scale) (hn : 1 ≤ n) (u : graph S.A) :
    ‖u‖^2/2 ≤ (⟪balance S n u,u⟫_ℂ).re := by
  have he := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) (u-balance S n u) u).trans (mul_le_mul_of_nonneg_right
      (balance_error S n _) (norm_nonneg _)))
  rw [inner_sub_left,Complex.sub_re,re_norm] at he
  have hb : step n ≤ 1/2 := by
    unfold step
    exact one_div_le_one_div_of_le (by norm_num)
      (by have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
          linarith)
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)]

theorem detect (hξ : RealCoeff M ξ)
    (ht : ∀ w, RealPacket M w → dot (fields S w) ξ = 0) : ξ = 0 := by
  funext i m
  let n := m.natAbs + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  obtain ⟨u,hu,he⟩ := cut_packet hξ n
  have hp (j : Fin r) (k : ℤ) : 0 ≤ (⟪fields S u j k,ξ j k⟫_ℂ).re := by
    rw [he,cut]
    split
    · exact le_trans (by positivity) (balance_positive S hn _)
    simp
  have hb := (sparse_fields S hu).nonneg ξ hp i m
  rw [ht u hu,he,cut,ite_eq_left (show m.natAbs ≤ n from Nat.le_succ _)] at hb
  have hh := (balance_positive S hn _).trans hb
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ i m)])


end Corner.Packets
