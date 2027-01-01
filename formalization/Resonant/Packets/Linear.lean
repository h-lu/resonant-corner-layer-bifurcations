module
public import Resonant.Packets.Spectral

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

lemma fields_add (S : Scale) (hu : RealPacket M u) (hw : RealPacket M w) :
    fields S (u+w) = fields S u + fields S w := by
  funext i m
  apply J_injective S.L S.A
  rw [Pi.add_apply,Pi.add_apply,map_add,field_val S hu,field_val S hw,field_val S (add hu hw)]
  exact ((read (mem (rapid hu i m))).add (read (mem (rapid hw i m)))).val.symm

lemma fields_sub (S : Scale) (hu : RealPacket M u) (hw : RealPacket M w) :
    fields S (u-w) = fields S u - fields S w := by
  rw [eq_sub_iff_add_eq,← fields_add S (sub hu hw) hw,sub_add_cancel]

lemma fields_scale (S : Scale) (hu : RealPacket M u) (a : ℝ) :
    fields S (a • u) = coeffScale a (fields S u) := by
  funext i m
  apply J_injective S.L S.A
  rw [coeffScale,Pi.smul_apply,Pi.smul_apply,map_smul,field_val S hu,field_val S (smul hu a)]
  rw [Pi.smul_apply,Pi.smul_apply,← Complex.coe_smul]
  exact ((read (mem (rapid hu i m))).smul _).val.symm

lemma fields_zero (S : Scale) (r : ℕ) : fields S (0 : Packet r) = 0 := by
  funext i m
  simp [fields,code,packetJet,encoded_zero]

lemma dot_fields_add (hu : RealPacket M u) (hw : RealPacket M w) (ξ : Coeff S r) :
    dot (fields S (u+w)) ξ = dot (fields S u) ξ + dot (fields S w) ξ := by
  rw [fields_add S hu hw]
  simp only [dot,Pi.add_apply,inner_add_left,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [((sparse_fields S hu).sum ξ i).tsum_add ((sparse_fields S hw).sum ξ i),Complex.add_re]

lemma dot_fields_sub (hu : RealPacket M u) (hw : RealPacket M w) (ξ : Coeff S r) :
    dot (fields S (u-w)) ξ = dot (fields S u) ξ - dot (fields S w) ξ := by
  rw [fields_sub S hu hw,dot_comm,dot_sub ξ (sparse_fields S hu) (sparse_fields S hw),
    dot_comm ξ,dot_comm ξ]

lemma dot_fields_sum (he : ∀ j, RealPacket M (e j)) (x : E k) (ξ : Coeff S r) :
    dot (fields S (packetSum e x)) ξ = ∑ j, x j * dot (fields S (e j)) ξ := by
  let f (j : Fin k) := x j • e j
  have h (j : Fin k) : RealPacket M (f j) := smul (he _) _
  suffices ∀ I : Finset (Fin k), dot (fields S (∑ j ∈ I, f j)) ξ =
      ∑ j ∈ I, x j * dot (fields S (e j)) ξ from this _
  intro I
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,fields_zero,dot_comm,dot_zero]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,dot_fields_add (h j) (sum I (fun i _ => h i)),
      ih,show f j = _ from rfl,fields_scale _ (he j),dot_scale_left]

lemma expanded (hu : RealPacket M u) (hw : RealPacket M w) (S : Scale) :
    period * packetPair u w = dot (fields S u) (metric S (fields S w)) :=
  full_pair S (embedded hu) (embedded hw)

lemma pair_sum (he : ∀ j, RealPacket M (e j)) (x : E k) (hw : RealPacket M w) (S : Scale) :
    packetPair (packetSum e x) w = ∑ j, x j * packetPair (e j) w := by
  apply mul_left_cancel₀ positive.ne'
  rw [expanded (combination he x) hw S,dot_fields_sum he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,expanded (he j) hw S]

lemma pair_symm (hu : RealPacket M u) (hw : RealPacket M w) (S : Scale) :
    packetPair u w = packetPair w u := full_symm S (embedded hu) (embedded hw)


end Corner.Packets
