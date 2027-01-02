module
public import Resonant.PacketBounds.Square

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}
variable {I : ι → Set ℝ} {d : Fin k → Packet r} {J : ι → Fin k → Packet r}


lemma rebuild (S : Scale) (he : MFrame v M h A e) (hd : MFrame v M h A d) (j : Fin k) :
    e j = packetSum d (coords d (e j)) := by
  let w := Packets.project d (e j)
  have hw : RealPacket M w := project_real hd.2.1 (he.2.1 _)
  have hp := project_perp hd (he.2.1 j) S
  have ht : MPerp e w := by
    apply (orth_iff he.2.1 hw S).mp
    refine frame_test he _ (fun l hl p hh => ?_)
    rw [← expanded hh.1 hw S,PacketGap.avoid_of_perp S hd hl hw hp p hh,mul_zero]
  by_contra hn
  have hx := PacketFrame.pair_pos S hw (sub_ne_zero.mpr hn)
  have hz (i : Fin k) : packetPair (d i) w = 0 := hp i
  have hb : packetPair w w = 0 := by
    calc
      packetPair w w = packetPair (e j) w -
          packetPair (packetSum d (coords d (e j))) w :=
        PacketFrame.pair_sub S (he.2.1 _) (Packets.combination hd.2.1 _) hw
      _ = 0 := by rw [ht j,pair_sum hd.2.1 _ hw S]; simp [hz]
  exact hx.ne' hb

lemma Tame.congr (hu : Tame R M U) (he : W =ᶠ[R.l] U) : Tame R M W := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  refine ⟨(he.and hu.real).mono (fun _ h => h.1.symm ▸ h.2),
    ⟨C,hC,(he.and hb).mono (fun _ h => h.1.symm ▸ h.2)⟩,fun j => (hu.localize j).congr ?_⟩
  apply degrees_iff.mpr
  filter_upwards [he] with i hi m
  simp only [hi]

lemma Tame.change (S : Scale) (he : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (E₀ i))
    (hd : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (J i))
    (ht : ∀ j, Tame R M (fun i => J i j)) (j : Fin k) :
    Tame R M (fun i => E₀ i j) := by
  refine (Tame.combine (X := fun i => Packets.coords (J i) (E₀ i j)) ht (fun l => ?_)).congr
    ((he.and hd).mono fun _ h => rebuild S h.1 h.2 j)
  apply Cost.of_le (Rate.const R (show (0:ℝ) ≤ 1+1 by norm_num))
  filter_upwards [he,hd] with i hi hj
  change ‖packetPair (J i l) (E₀ i j)‖ ≤ _
  rw [Real.norm_eq_abs]
  simpa only [hj.2.2.1,hi.2.2.1,ite_true] using
    PacketGap.cross S (hj.2.1 l) (hi.2.1 j)

theorem Control.frame (H : Control v M S) (he : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (E₀ i))
    (ha : 0 ≤ a) (hb : ∀ᶠ i in R.l, ∀ l ∈ I i, |l| ≤ a) (j : Fin k) :
    Tame R M (fun i => E₀ i j) := by
  have hf : ∀ᶠ i in R.l, ∃ d : Fin k → Packet r, ∃ b : Fin k → ℝ,
      MFrame v M (R.h i) (I i) d ∧ ∀ j, b j ∈ I i ∧ MMode v M (R.h i) (b j) (d j) := by
    filter_upwards [he,H.systems R] with i hi ⟨P⟩
    obtain ⟨d,hd,b,ht⟩ := PacketFrame.basis P hi.1
    exact ⟨d,b,hd,ht⟩
  obtain ⟨d,b,hd⟩ := ReverseTransfer.select₂ hf
  refine Tame.change S he (hd.mono fun _ h => h.1) (fun l => ?_) j
  exact H.mode (hd.mono fun _ h => (h.2 l).2) ha
    ((hb.and hd).mono fun _ h => h.1 _ (h.2.2 l).1)

end Corner.PacketBounds
