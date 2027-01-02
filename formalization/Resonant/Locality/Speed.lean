module
public import Resonant.Locality.Common

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def rate (d : Data N) (U : Family N) (h a : ℝ) (u : Field N) :=
  2*a + ∫ x in d.Ω, density d U h u x

lemma mode_same (he : Same d u w) (hm : Mode d h u a φ) : Mode d h w a φ := by
  refine ⟨hm.1,hm.2.1,fun x hx => ?_⟩
  rw [← hm.2.2 _ hx,P,P,Lin,Lin,he (subset_closure hx)]

lemma count_same {J : Set ℝ} (he : Same d u w) (hm : Count d h u J i) : Count d h w J i := by
  have hs {u w : Field N} (hh : Same d u w) (i : ℕ)
      (h₀ : ∃ vals : Fin i → ℝ, ∃ e : Fin i → Field N,
        (∀ i, vals i ∈ J ∧ Mode d h u (vals i) (e i)) ∧
        ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0) :
      ∃ vals : Fin i → ℝ, ∃ e : Fin i → Field N,
        (∀ i, vals i ∈ J ∧ Mode d h w (vals i) (e i)) ∧
        ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0 := by
    obtain ⟨m,g,hg,hp⟩ := h₀
    exact ⟨m,g,fun i => ⟨(hg i).1,mode_same hh (hg i).2⟩,hp⟩
  exact ⟨hs he _ hm.1,fun _ h => hm.2 (hs (fun _ h => (he h).symm) _ h)⟩

lemma order_same (he : Same d u w) (ho : Ordered d h u i b) : Ordered d h w i b := by
  obtain ⟨⟨φ,hm⟩,m,n,h₁,h₂,h₃,h₄⟩ := ho
  exact ⟨⟨φ,mode_same he hm⟩,m,n,count_same he h₁,count_same he h₂,h₃,h₄⟩

lemma Site.speed (P : Site v B D U F S a) (R : Regime ι) :
    ∀ᶠ m in R.l, Same B.d (F (R.h m)) (U (R.h m)) →
      ∀ i b φ, Ordered B.d (R.h m) (F (R.h m)) i b → Count B.d (R.h m) (F (R.h m)) {b} 1 →
      Mode B.d (R.h m) (F (R.h m)) b φ →
      speedForm B.d U (R.h m) φ = rate B.d U (R.h m) b φ ∧
      ∃ l, l (R.h m) = b ∧ SimpleSpeed B.d U (R.h m) i φ l := by
  obtain ⟨ε,hε,hs⟩ := Crossing.interval B P.ref.1
  filter_upwards [R.pos,R.down.eventually (Ioo_mem_nhdsGT hε),
    R.down.eventually (Virial.regular B.ok P.ref.1)] with m hh ht hr he i b φ ho hc hm
  have hm' := mode_same he hm
  exact ⟨speed_density B.ok hh hr hm',Isolate.speed_at_ordered hs ht (order_same he ho)
    (count_same he hc) hm'⟩

end Corner.Locality
