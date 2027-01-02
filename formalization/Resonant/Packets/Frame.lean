module
public import Resonant.Packets.Linear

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

lemma frame_coord (hF : MFrame v M h A e) (x : E k) (j : Fin k) (S : Scale) :
    packetPair (e j) (packetSum e x) = x j := by
  have he := hF.2.1
  rw [pair_symm (he _) (combination he _) S,pair_sum he x (he j) S]
  simp [hF.2.2.1]

lemma pair_coord (hF : MFrame v M h A e) (x y : E k) (S : Scale) :
    packetPair (packetSum e x) (packetSum e y) = ∑ i, x i * y i := by
  rw [pair_sum hF.2.1 x (combination hF.2.1 y) S]
  simp_rw [fun j => frame_coord hF y j S]

lemma rows_total {x : Fin k → E k} (ho : ∀ i j, (∑ l, x i l * x j l) = if i = j then 1 else 0)
    (y : Fin k → ℝ) (he : ∀ i, ∑ j, x i j * y j = 0) : ∀ j, y j = 0 := by
  let B : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun z i := ∑ j, x i j * z j
      map_add' z t := by funext i; simp [mul_add,Finset.sum_add_distrib]
      map_smul' a z := by funext i; simp [Finset.mul_sum,mul_left_comm] }
  have hs : Function.Surjective B := by
    intro z
    refine ⟨fun j => ∑ i, x i j * z i,?_⟩
    funext i
    change (∑ j, x i j * ∑ l, x l j * z l) = _
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,ho]
    simp
  have hi := LinearMap.injective_iff_surjective.mpr hs
  have hy : y = 0 := hi ((funext he).trans (map_zero B).symm)
  simp [hy]

lemma witnesses (hF : MFrame v M h A e) :
    ∃ b : Fin k → ℝ, ∃ p : Fin k → Packet r,
      (∀ j, b j ∈ A ∧ MMode v M h (b j) (p j)) ∧
      ∀ i j, packetPair (p i) (p j) = if i = j then 1 else 0 := by
  obtain ⟨b,p,hp,ho⟩ := hF.1.1
  refine ⟨b,p,hp,fun i j => ?_⟩
  split
  next he => rw [he,(hp j).2.2.1]
  next he => exact ho i j he

lemma frame_test (hF : MFrame v M h A e) (ξ : Coeff S r)
    (ht : ∀ b ∈ A, ∀ p, MMode v M h b p → dot (fields S p) ξ = 0) :
    ∀ j, dot (fields S (e j)) ξ = 0 := by
  obtain ⟨b,p,hp,ho⟩ := witnesses hF
  choose x hx using fun i => hF.2.2.2 _ (hp i).1 _ (hp i).2
  have h (i j : Fin k) : (∑ l, x i l * x j l) = if i = j then 1 else 0 := by
    rw [← pair_coord hF _ _ S,hx,hx,ho]
  refine rows_total h (fun j => dot (fields S (e j)) ξ) fun i => ?_
  rw [← dot_fields_sum hF.2.1,hx]
  exact ht _ (hp i).1 _ (hp i).2

lemma test_span (hF : MFrame v M h A e) {ξ : Coeff S r}
    (he : ∀ j, dot (fields S (e j)) ξ = 0) (ha : a ∈ A) (hu : MMode v M h a u) :
    dot (fields S u) ξ = 0 := by
  obtain ⟨x,rfl⟩ := hF.2.2.2 a ha u hu
  rw [dot_fields_sum hF.2.1]
  simp [he]


end Corner.Packets
