module
public import Resonant.Packets.Frame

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

def coords (e : Fin k → Packet r) (u : Packet r) : E k :=
  WithLp.toLp 2 (fun j => packetPair (e j) u)

def project (e : Fin k → Packet r) (u : Packet r) := u - packetSum e (coords e u)

def Orth (e : Fin k → Packet r) (ξ : Coeff S r) :=
  ∀ j, dot (fields S (e j)) (metric S ξ) = 0

lemma orth_full (he : ∀ j, RealPacket M (e j)) (hY : realDomain M Y) (S : Scale) :
    Orth e (code S Y) ↔ ∀ j, fullPair (packetJet (e j)) Y = 0 := by
  unfold Orth fields
  simp_rw [fun j => (full_pair S (embedded (he j)) hY).symm,mul_eq_zero,
    or_iff_right positive.ne']

lemma orth_iff (he : ∀ j, RealPacket M (e j)) (hu : RealPacket M u) (S : Scale) :
    Orth e (fields S u) ↔ MPerp e u := orth_full he (embedded hu) S

lemma project_real (he : ∀ j, RealPacket M (e j)) (hu : RealPacket M u) :
    RealPacket M (project e u) := sub hu (combination he _)

lemma project_perp (hF : MFrame v M h A e) (hu : RealPacket M u) (S : Scale) :
    MPerp e (project e u) := by
  have he := hF.2.1
  let w := packetSum e (coords e u)
  have hw : RealPacket M w := combination he _
  intro j
  apply mul_left_cancel₀ positive.ne'
  rw [pair_symm (he j) (project_real he hu) S,expanded (project_real he hu) (he j) S,
    project,dot_fields_sub hu hw,← expanded hu (he j) S,← expanded hw (he j) S,
    pair_symm hw (he j) S,pair_symm hu (he j) S,frame_coord hF _ j S,mul_zero]
  exact sub_self _

lemma project_orth (hF : MFrame v M h A e) (hu : RealPacket M u) (S : Scale) :
    Orth e (fields S (project e u)) :=
  (orth_iff hF.2.1 (project_real hF.2.1 hu) S).mpr (project_perp hF hu S)

lemma project_pair (he : ∀ j, RealPacket M (e j)) (hu : RealPacket M u)
    (hξ : ∀ j, dot (fields S (e j)) ξ = 0) : dot (fields S (project e u)) ξ = dot (fields S u) ξ := by
  rw [project,dot_fields_sub hu (combination he _),dot_fields_sum he]
  simp [hξ]

lemma project_metric (he : ∀ j, RealPacket M (e j)) (hu : RealPacket M u) (hξ : Orth e ξ) :
    dot ξ (metric S (fields S (project e u))) = dot ξ (metric S (fields S u)) := by
  rw [metric_symm,project_pair he hu hξ,metric_symm]

lemma Orth.sub (he : ∀ j, RealPacket M (e j)) (hξ : Orth e ξ) (hη : Orth e η) :
    Orth e (ξ-η) := by
  intro i
  rw [metric_sub,(sparse_fields S (he i)).dot_sub,hξ i,hη i,sub_zero]

namespace System

variable (P : System v M h) {ξ : Coeff P.S r}

lemma frame_op (hF : MFrame v M h A e) (hξ : Orth e ξ) :
    ∀ j, dot (fields P.S (e j)) (P.operate ξ) = 0 := by
  refine frame_test hF _ fun a ha u hu => ?_
  have hh : P.Eigen a (fields P.S u) := P.test_eigen (embedded hu.1) hu.2.2
  rw [P.op_symm,hh,dot_scale,metric_symm,test_span hF hξ ha hu,mul_zero]

lemma project_op (hF : MFrame v M h A e) (hu : RealPacket M u) (hξ : Orth e ξ) :
    dot ξ (P.operate (fields P.S (project e u))) = dot ξ (P.operate (fields P.S u)) := by
  rw [P.op_symm,project_pair hF.2.1 hu (P.frame_op hF hξ),P.op_symm]

end System


end Corner.Packets
