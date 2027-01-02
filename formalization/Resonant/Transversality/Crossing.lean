module
public import Resonant.Transversality.Solution

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


open Locality
variable {m Y : Line} {W : ℝ → ℝ → Field N}

lemma smooth_branch (he : Embeds d {z | |z.1| ≤ r ∧ z.2^2 = -m z.1} W)
    (hb : |b| ≤ r) (hy : Y b ^ 2 = -m b) (hc : ContDiffAt ℝ ∞ Y b) :
    ∀ x ∈ d.closed, ContDiffAt ℝ 1 (Function.uncurry (fun t => W t (Y t))) (b,x) := by
  obtain ⟨O,_,hO,e,g,h⟩ := he
  intro x hx
  have hm := ((h (b,Y b) (hO ⟨hb,hy⟩)).1 x hx).1
  exact (hm.comp (f := fun a : ℝ × E N => ((a.1,Y a.1),a.2)) (b,x)
    ((contDiffAt_fst.prodMk (hc.comp (f := Prod.fst) (b,x) contDiffAt_fst)).prodMk
      contDiffAt_snd)).of_le (by simp)

def clear (B : Base N) (U D : Set (E N)) (C : ℝ) (M : ℕ) (h : ℝ) :=
  ∀ f, Layer B.d D C M 0 h f → separated U (sample B f) (mean B)

lemma no_crossing (ho : all 1 0 U (mean B))
    (hs : ∀ t : ℝ, |t| ≤ r → clear B U D C M (timeH h t))
    (hw : Branches B.d D C M 0 h r n m W) : ¬ OneCrossing B.d r m W := by
  rintro ⟨b,hb,hm,_,_,_,Y,Z,hY,_⟩
  have hy (t : ℝ) (ht : |t| ≤ r) : Y t ^ 2 = -m t :=
    ((hY t ht).2.2 _).mpr (Or.inl rfl)
  have hl (t : ℝ) (ht : |t| ≤ r) : Layer B.d D C M 0 (timeH h t) (W t (Y t)) :=
    (hw.2.1 t ht).2.2.1.1 _ (hy t ht)
  have hf : ∀ᶠ t in 𝓝 b, Solves B.d (timeH h t) (W t (Y t)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hb)] with t ht
    exact (hl _ ht.le).2.1.1
  have hr := moving_regular (W := fun t => W t (Y t)) ho (hs b hb.le _ (hl _ hb.le)) hf
    (smooth_branch hw.1 hb.le (hy _ hb.le) (hY b hb.le).1)
  have hz : Y b = 0 := sq_eq_zero_iff.mp (by rw [hy b hb.le,hm,neg_zero])
  have hi := (hw.2.1 b hb.le).2.2.2 _ (hy _ hb.le)
  rw [hz] at hi hr
  exact hr (singular hi)

lemma alternatives (ho : all 1 0 U (mean B))
    (hs : ∀ t : ℝ, |t| ≤ r → clear B U D C M (timeH h t))
    (hw : Branches B.d D C M 0 h r n m W) :
    Two m r ∨ TwoFolds B.d h r m W := by
  obtain ⟨b,_,_,hl,hc,hr⟩ := hw.2.2.2.2
  rcases lt_trichotomy (m b) 0 with h|h|h
  · exact Or.inl (hl h)
  · exact (no_crossing ho hs hw (hc h)).elim
  · exact Or.inr (hr h)

lemma centers (ho : all 0 (h^3) U (mean B)) (hs : clear B U D C M h) :
    ∀ f, Layer B.d D C M 0 h f → Regular B.d h f :=
  fun _ hf => fixed_regular hf.2.1.1 (read_sol B hf.2.1.1) ho (hs _ hf)

end Corner.Transversality
