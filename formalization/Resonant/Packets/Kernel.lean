module
public import Resonant.Packets.Preimage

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

def CoversNull (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (A : Set ℝ) :=
  ∀ w, MMode v M h 0 w → (0:ℝ) ∈ A

namespace System

variable (P : System v M h) {ξ η ζ : Coeff P.S r}

lemma kernel_orth (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (hr : RealCoeff M ξ) (hξ : P.operate ξ = 0) (hη : Orth e η) :
    dot ξ (metric P.S η) = 0 := by
  by_cases hn : ξ = 0
  · rw [hn,dot_comm,dot_zero]
  obtain ⟨u,hu,a,ha,h⟩ := P.kernel_normalize hr hn hξ
  have ht := test_span hF hη (hc u hu) hu
  rw [h,dot_scale_left] at ht
  exact (mul_eq_zero.mp ht).resolve_left ha.ne'

lemma kernel_trivial (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (hr : RealCoeff M ξ) (hξ : P.operate ξ = 0) (ho : Orth e ξ) : ξ = 0 := by
  by_contra hn
  exact (metric_pos (P.kernel hξ).sparse hn).ne' (P.kernel_orth hF hc hr hξ ho)

lemma unique (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (hr : RealCoeff M ξ) (hs : RealCoeff M η) (hξ : Orth e ξ) (hη : Orth e η)
    (he : P.operate ξ = P.operate η) : ξ = η := by
  apply sub_eq_zero.mp
  exact P.kernel_trivial hF hc (hr.sub hs) (by rw [P.op_sub,he,sub_self]) (hξ.sub hF.2.1 hη)

lemma compatible (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (hr : RealCoeff M ξ) (hs : Sparse ξ) (ho : Orth e ξ) :
    ∃ η, RealCoeff M η ∧ Sparse η ∧ P.operate η = metric P.S ξ := by
  obtain ⟨η,hη,hb,he⟩ := P.choose_preimage hr.metric hs.metric
  refine ⟨η,hη,hb,?_⟩
  let ζ := metric P.S ξ - P.operate η
  have hz : Sparse ζ := hs.metric.sub (P.sparse_operate hb)
  have hm : RealCoeff M ζ := hr.metric.sub (P.real_operate hη)
  have hc' := P.kernel_orth hF hc hm he ho
  have hl : dot ζ ζ = 0 := by
    change dot ζ (metric P.S ξ - P.operate η) = _
    rw [hz.dot_sub,hc',P.op_symm,he,dot_zero,sub_zero]
  exact (sub_eq_zero.mp (hz.definite hl)).symm

lemma solve_projected (hF : MFrame v M h A e) (hc : CoversNull v M h A) (hu : RealPacket M u)
    (ho : MPerp e u) :
    ∃ w, RealPacket M w ∧ P.operate (fields P.S w) = metric P.S (fields P.S u) := by
  obtain ⟨η,hη,hb,he⟩ := P.compatible hF hc (conj_field P.S hu) (sparse_fields P.S hu)
    ((orth_iff hF.2.1 hu P.S).mpr ho)
  have hr (i : Fin r) (m : ℤ) : Rapid (η i m) := by
    apply (P.regular i m).solve (rapid hu i m)
    rw [← field_val P.S hu]
    exact congrFun (congrFun he i) m
  obtain ⟨w,hw,hh⟩ := synthesize hη hr hb
  exact ⟨w,hw,by rw [hh,he]⟩

end System


end Corner.Packets
