module
public import Resonant.Packets.Project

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
variable {A : Set ℝ} {x₀ x₁ : E k}

/-- Range-valued solution up to the kernel component of the forcing. -/
def Preimage (L : Problem S) (x y : graph S.A) :=
  (∃ z, L.T z = y) ∧ L.T (x-L.T y) = 0

lemma split_kernel (L : Problem S) (x : graph S.A) :
    ∃ z, L.T (x-L.T z) = 0 := by
  let K := L.T.toLinearMap.ker
  have hc : IsClosed (K : Set (graph S.A)) := L.T.isClosed_ker
  let : CompleteSpace K := hc.completeSpace_coe
  have he : x - K.starProjection x ∈ L.T.toLinearMap.range := by
    rw [L.range_eq]
    exact Submodule.sub_starProjection_mem_orthogonal _
  obtain ⟨z,hz⟩ := he
  change L.T z = x - K.starProjection x at hz
  refine ⟨z,?_⟩
  rw [hz,sub_sub_cancel]
  exact (K.orthogonalProjectionOnto x).property

lemma preimage_exists (L : Problem S) (x : graph S.A) :
    ∃ y, Preimage L x y := by
  obtain ⟨z,hz⟩ := split_kernel L x
  obtain ⟨w,hw⟩ := split_kernel L z
  rw [map_sub,sub_eq_zero] at hw
  exact ⟨_,⟨w,rfl⟩,by rwa [← hw]⟩

lemma range_kernel (L : Problem S) (hu : ∃ z, L.T z = u₂) (he : L.T u₂ = 0) : u₂ = 0 := by
  obtain ⟨z,hz⟩ := hu
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    ⟪u₂,u₂⟫_ℂ = ⟪L.T z,u₂⟫_ℂ := by rw [hz]
    _ = 0 := by rw [L.symm,he,inner_zero_right]

lemma Preimage.unique {L : Problem S} (hu : Preimage L w₂ u₂) (hv : Preimage L w₂ v₂) :
    u₂ = v₂ := by
  obtain ⟨⟨z,hz⟩,hu⟩ := hu
  obtain ⟨⟨t,ht⟩,hv⟩ := hv
  refine sub_eq_zero.mp (range_kernel L ⟨z-t,by rw [map_sub,hz,ht]⟩ ?_)
  rw [map_sub,sub_eq_zero] at hu hv
  exact range_kernel L ⟨_,rfl⟩ (by rw [map_sub,map_sub,← hu,← hv,sub_self])

lemma Preimage.zero {L : Problem S} (h : Preimage L 0 u₂) : u₂ = 0 :=
  h.unique ⟨⟨0,map_zero _⟩,by simp⟩

namespace System

variable (P : System v M h) {ξ η : Coeff P.S r}

lemma preimage_mirror {x y : graph P.S.A} (he : Preimage (P.mode i m) x y) :
    Preimage (P.mode i (-m)) (reflect P.S x) (reflect P.S y) := by
  obtain ⟨⟨z,hz⟩,he⟩ := he
  exact ⟨⟨reflect P.S z,by rw [P.mode_reflect,hz]⟩,by
    rw [P.mode_reflect,← reflect_sub,P.mode_reflect,he,reflect_zero]⟩

lemma choose_preimage (hr : RealCoeff M ξ) (hs : Sparse ξ) :
    ∃ η : Coeff P.S r, RealCoeff M η ∧ Sparse η ∧ P.operate (ξ-P.operate η) = 0 := by
  choose η he using fun i m => preimage_exists (P.mode i m) (ξ i m)
  have hz (i : Fin r) (m : ℤ) (h : ξ i m = 0) : η i m = 0 := by
    have hh := he i m
    rw [h] at hh
    exact hh.zero
  refine ⟨η,fun i m => ⟨?_,fun hp hm => hz i m ((hr i m).2 hp hm)⟩,
    fun i => (hs i).subset (fun m hm h => hm (hz i m h)),?_⟩
  · have hh := he i (-m)
    rw [(hr i m).1] at hh
    exact hh.unique (P.preimage_mirror (he i m))
  · exact funext fun i => funext fun m => (he i m).2

end System



namespace System

variable (P : System v M h) {ξ η : Coeff P.S r}

lemma kernel (hξ : P.operate ξ = 0) : P.Eigen 0 ξ := by
  simp [Eigen,hξ,coeffScale]

lemma kernel_normalize (hr : RealCoeff M ξ) (hn : ξ ≠ 0) (hξ : P.operate ξ = 0) :
    ∃ u, MMode v M h 0 u ∧ ∃ a > (0:ℝ), fields P.S u = coeffScale a ξ := by
  have he := P.kernel hξ
  obtain ⟨w,hw,hw'⟩ := he.synthesize hr
  let d := dot ξ (metric P.S ξ)
  have hd : 0 < d := metric_pos he.sparse hn
  let a := Real.sqrt (period/d)
  have hp : 0 < a := Real.sqrt_pos.mpr (div_pos positive hd)
  have hs := smul hw a
  have h : fields P.S (a • w) = coeffScale a ξ := by rw [fields_scale _ hw,hw']
  refine ⟨a • w,P.eigen_packet hs (P.kernel ?_) ?_,a,hp,h⟩
  · rw [h,P.op_scale,hξ]
    simp [coeffScale]
  · apply mul_left_cancel₀ positive.ne'
    rw [expanded hs hs P.S,h,metric_scale,dot_scale,dot_scale_left,mul_one]
    change a * (a * d) = period
    rw [← mul_assoc,← sq,show a^2 = period/d from Real.sq_sqrt (div_pos positive hd).le,
      div_mul_cancel₀ _ hd.ne']

end System


end Corner.Packets
