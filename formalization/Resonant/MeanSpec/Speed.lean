module
public import Resonant.MeanSpec.Density

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

def speedR (d : Data N) (D : Set (E N)) (Λ : Refs N) (p : Field N) :=
  Locality.rate (d.mean p) (baseR d D Λ p)

lemma Trial.speed (H : Trial R v B S D Λ a δ P F) :
    ∀ᶠ m in R.l, Same B.d (F m) (baseR B.d D Λ (P m) (R.h m)) →
      ∀ i b φ, Ordered B.d (R.h m) (field B P F m) i b →
      Count B.d (R.h m) (field B P F m) {b} 1 → Mode B.d (R.h m) (field B P F m) b φ →
      speedForm (B.d.mean (P m)) (baseR B.d D Λ (P m)) (R.h m) φ =
        speedR B.d D Λ (P m) (R.h m) b φ ∧
      ∃ l, l (R.h m) = b ∧ SimpleSpeed (B.d.mean (P m)) (baseR B.d D Λ (P m)) (R.h m) i φ l := by
  obtain ⟨ε,hε,hs⟩ := (nhdsGT_basis 0).mem_iff.mp (H.setup.smooth.and H.setup.regular)
  filter_upwards [R.down.eventually (Ioo_mem_nhdsGT hε),H.picks,
    R.down.eventually (virial H.setup.toSheet)] with m ht hp hr he i b φ ho hc hm
  let A : Base N := ⟨B.d.mean (P m),H.setup.geom hp⟩
  have ha : Crossing.Interval A (baseR B.d D Λ (P m)) ε :=
    fun _ hh => ⟨hh.1,((hs hh).1 _ hp).1,((hs hh).2 _ hp).2⟩
  have h₀ : Same B.d (F m) (F m) := fun _ _ => rfl
  have h₁ : Same A.d (F m) (baseR B.d D Λ (P m) (R.h m)) := he
  have hm' := mode_same h₁ ((mode_iff (p := P m) h₀).mpr hm)
  exact ⟨speed_density A.ok ht.1 (hr _ hp) hm',
    Isolate.speed_at_ordered ha ht (order_same h₁ ((ordered_iff (p := P m) h₀).mpr ho))
      (count_same h₁ ((count_iff (p := P m) h₀).mpr hc)) hm'⟩

lemma Aligned.rate_close (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
    (hb : 0 < b) (hb' : b < B.d.r₀) :
    Cost R true (fun i => speedR B.d D Λ (P i) (R.h i) (α i) (Y i) -
      speedR B.d D Λ (Q i) (R.h i) (β i) (W i)) := by
  have he := flat_integral (finite_vol B.ok (Subset.rfl : B.d.Ω ⊆ B.d.Ω)) (H.density_match hb hb')
  refine ((H.close.mul_left (Cost.const _ (2:ℝ))).add he).congr ?_
  filter_upwards [H.bridge.left.integrable H.left,H.bridge.right.integrable H.right] with i hi hj
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj]
  simp only [speedR,Locality.rate,densR,show (B.d.mean (P i)).Ω = B.d.Ω from rfl,
    show (B.d.mean (Q i)).Ω = B.d.Ω from rfl]
  ring



lemma Aligned.speeds (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
    (hb : 0 < b) (hb' : b < B.d.r₀) (K : ℝ) :
    ∀ᶠ i in R.l, Same B.d (F i) (baseR B.d D Λ (P i) (R.h i)) →
      Same B.d (G i) (baseR B.d D Λ (Q i) (R.h i)) →
      |speedForm (B.d.mean (P i)) (baseR B.d D Λ (P i)) (R.h i) (Y i) -
        speedForm (B.d.mean (Q i)) (baseR B.d D Λ (Q i)) (R.h i) (W i)| ≤ R.h i^K ∧
      ∃ l m, l (R.h i) = α i ∧ m (R.h i) = β i ∧
        SimpleSpeed (B.d.mean (P i)) (baseR B.d D Λ (P i)) (R.h i) (I i) (Y i) l ∧
        SimpleSpeed (B.d.mean (Q i)) (baseR B.d D Λ (Q i)) (R.h i) (I i) (W i) m ∧
        |logD 1 l (R.h i) - logD 1 m (R.h i)| ≤ R.h i^K := by
  filter_upwards [H.event,H.rate_close hb hb' K,H.bridge.left.speed,H.bridge.right.speed]
    with i hi he h₁ h₂ hs ht
  obtain ⟨hl,l,h₀,hp⟩ := h₁ hs _ _ _ hi.1.left.ord hi.1.left.simple hi.2.1
  obtain ⟨hm,m,hm',hq⟩ := h₂ ht _ _ _ hi.1.right.ord hi.1.right.simple hi.2.2
  rw [hl,hm]
  exact ⟨he,l,m,h₀,hm',hp,hq,by rw [hp.2.2.2,hq.2.2.2,hl,hm]; exact he⟩


end Corner.MeanSpec
