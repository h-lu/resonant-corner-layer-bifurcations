module
public import Resonant.SingularPatch.Core

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

def valid (tor : Bool) (k : ℕ) (B C : ℝ) :=
  if tor then k = 4 ∧ 0 < B ∧ B + C ≠ 0 else k = 2

lemma upper_phase (hv : valid tor k B C) (ht : 0 < t)
    {i : Fin 3} (hi : Active tor t B C i) :
    correction tor B C i + phaseDim i < k := by
  cases tor
  · exact (ht.not_gt hi.2).elim
  change k = 4 ∧ 0 < B ∧ B + C ≠ 0 at hv
  have he : i.val = 2 := by
    by_contra hn
    simp [Active,hn,ht.not_gt] at hi
  have hn : t * (B+C) < 0 := by simpa [Active,he] using hi
  have ha := neg_of_mul_neg_right hn ht.le
  have hb : 0 < B-C := by linarith [hv.2.1]
  simp [correction,phaseDim,he,hv.1,ha,hb.not_gt]

lemma lower_phase (hB : 0 < B) (hc : B+C < 0) (ht : t < 0)
    {i : Fin 3} (hi : Active true t B C i) :
    0 < correction true B C i := by
  have he : i.val ≠ 2 := by
    intro h
    have hn : t * (B+C) < 0 := by simpa [Active,h] using hi
    exact (mul_pos_of_neg_of_neg ht hc).not_gt hn
  simp [correction,he,show C < B by linarith]

variable (h : Patch d U χ H A M θ r o t)
    (he : AtEnd d U f χ tor o (timeH H t) t r B C)
include h he

lemma Patch.center : present χ.G r (if t < 0 then k else 0) t := by
  obtain ⟨x,hx,_,hi,_⟩ := he
  exact ⟨x,hx,0,h.marks hx hi⟩

lemma Patch.range (hn : present χ.G r n t) :
    n = (if t < 0 then k else 0) ∨
      ∃ i : Fin 3, Active tor t B C i ∧ correction tor B C i ≤ n ∧
        n ≤ correction tor B C i + phaseDim i := by
  obtain ⟨x,hx,_,hi,g,_,a,_,ha,hg⟩ := he
  obtain ⟨y,hy,l,hl⟩ := hn
  by_cases heq : y = x
  · subst y
    exact .inl (RootMotion.unique hl (h.marks hx hi)).1
  obtain ⟨z,hz,rfl⟩ := ha.surjOn (show y ∈ rootBall χ t r \ {x} from ⟨hy,heq⟩)
  obtain ⟨m,j,hf,hm,_⟩ := hg z hz
  rw [(RootMotion.unique hl hm).1]
  exact .inr ⟨_,hz.1,Nat.le_add_right _ _,Nat.add_le_add_left (bound hf) _⟩

lemma Patch.right (hv : valid tor k B C) (ht : 0 < t) :
    present χ.G r 0 t ∧ ¬present χ.G r k t := by
  constructor
  · simpa [ht.not_gt] using h.center he
  intro hn
  rcases h.range he hn with hk | ⟨_,hi,_,hl⟩
  · rw [ite_eq_right ht.not_gt] at hk
    cases tor <;> simp [valid,hk] at hv
  exact (upper_phase hv ht hi).not_ge hl

omit he in
lemma Patch.no_zero (he' : AtEnd d U f χ true o (timeH H t) t r B C)
    (hB : 0 < B) (hc : B+C < 0) (ht : t < 0) (hk : 0 < k) :
    ¬present χ.G r 0 t := by
  intro hn
  rcases h.range he' hn with heq | ⟨_,hi,hl,_⟩
  · rw [ite_eq_left ht] at heq
    exact hk.ne heq
  exact (lower_phase hB hc ht hi).not_ge hl

omit he in
lemma Patch.coalesce (hf : SimpleFolds d) (hx : x ∈ zeros χ.G r t) (hn : ¬simple χ.G t x)
    (hy : y ∈ zeros χ.G r t) (hm : ¬simple χ.G t y) : x = y :=
  h.unique x hx y hy ((hf.1 _ _ (h.singular hx hn)).2 _ (h.singular hy hm))

omit he in
lemma Patch.overlap (hf : SimpleFolds d) (hx : affects χ.G r n t x)
    (hy : affects χ.G r m t y) : n ≤ m + 1 := by
  have heq := h.coalesce hf hx.1 hx.2.1 hy.1 hy.2.1
  subst y
  obtain ⟨i,j,hi,hh,_⟩ := h.inertia x hx.1
  have hj : j = 1 := hh.2.unique (hf.1 _ _ (h.singular hx.1 hx.2.1)).1.2.1
  exact h.slice.collision hx hy (hj ▸ hi)

end Corner.SingularPatch
