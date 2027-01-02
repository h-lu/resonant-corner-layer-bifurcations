module
public import Resonant.Isolate.Margin

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}

structure Center (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (L A₀ : ℝ)
    (v : X B) : Prop where
  reg : At B U h
  mode : Simple (potential B U h) (reduced B U i h) v
  moment : h ^ A₀ ≤ pair B v (v*v)
  gap : ∀ j, j ≠ i → h ^ L ≤ |level B U j h|

lemma Center.gap_level (hc : Center B U h i L A₀ v) (a : ℝ) (ha : Level B.d h (U h) a)
    (hn : a ≠ level B U i h) : h ^ L ≤ |a| := by
  obtain ⟨j,rfl⟩ := hc.reg.occurs ha
  exact hc.gap j (fun h => hn (by rw [h]))

lemma center_index (hs : At B U h) (hφ : Mode B.d h (U h) a φ)
    (hc : Count B.d h (U h) {a} 1)
    (hg : ∀ b, Level B.d h (U h) b → b ≠ a → h ^ L ≤ |b|)
    (hm : h ^ A₀ ≤ cube B.d φ) :
    ∃ i v, level B U i h = a ∧ Center B U h i L A₀ v := by
  obtain ⟨i,hi⟩ := one_index hs.spectrum hc
  have he : level B U i h = a := (hs.level i).trans ((hi i).mpr rfl)
  let v := res B (classical_cont hφ.1)
  have hv : ∀ x : B.d.closed, φ x = v x := fun _ => rfl
  refine ⟨i,v,he,hs,?_,hm.trans_eq (pair_cube hv).symm,fun j hj => ?_⟩
  · rw [reduced,he]
    exact simple_of_mode hs hc hφ hv
  refine hg _ (hs.ordered j).1 ?_
  rw [hs.level]
  exact mt (hi j).mp hj

lemma seed (hs : Interval B U ε) (he : 0 < ε)
    (hi : Isolated B.d U H L A₀ 1) :
    ∃ (I : ℕ → ℕ) (v : ℕ → X B), SeqFlat H (fun i => level B U (I i) (H i)) ∧
      ∀ᶠ i in atTop, Center B U (H i) (I i) L A₀ (v i) := by
  obtain ⟨hh,_,_,b,hb,hg⟩ := hi
  have hv (i : ℕ) : ∃ (j : ℕ) (w : X B),
      (∃ j v, level B U j (H i) = b i ∧ Center B U (H i) j L A₀ v) →
      level B U j (H i) = b i ∧ Center B U (H i) j L A₀ w := by
    by_cases ha : ∃ j v, level B U j (H i) = b i ∧ Center B U (H i) j L A₀ v
    · obtain ⟨j,v,h⟩ := ha
      exact ⟨j,v,fun _ => h⟩
    exact ⟨0,0,fun h => (ha h).elim⟩
  choose I v hv using hv
  have h₁ : ∀ᶠ i in atTop, level B U (I i) (H i) = b i ∧ Center B U (H i) (I i) L A₀ (v i) := by
    filter_upwards [hg,(down hh).eventually (Ioo_mem_nhdsGT he)] with i hi ht
    obtain ⟨φ,hφ,hc,ha,hm⟩ := hi
    simp only [one_mul] at ha hm
    exact hv i (center_index (hs _ ht) hφ hc ha hm)
  refine ⟨I,v,?_,h₁.mono fun _ h => h.2⟩
  intro K hk
  obtain ⟨C,hc,ht⟩ := hb _ hk
  exact ⟨C,hc,(ht.and h₁).mono fun i hi => by simpa only [hi.2.1] using hi.1⟩

lemma power_window (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ)
    (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i)) :
    ∀ᶠ i in R.l, Margin B U (timeH (R.h i) (τ i)) (I i) (R.h i ^ L) := by
  filter_upwards [hc,neighbors hs he hw ht L,
    (time_down (flat_zero ht)).eventually (Ioo_mem_nhdsGT he),
    small (level_flat hs he hw ht hi) L (show (0:ℝ) < 1/8 by norm_num)]
      with i h₁ h₂ h₃ h₄
  exact ⟨hs _ h₃,Real.rpow_pos_of_pos h₁.reg.pos _,by rw [Real.norm_eq_abs] at h₄; linarith,
    fun j hj => h₂ _ (h₁.gap j hj)⟩


lemma margin_sequence (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (hi : Isolated B.d U H L A₀ 1) :
    ∃ (I : ℕ → ℕ) (v : ℕ → X B), SeqFlat H (fun i => level B U (I i) (H i)) ∧
      (∀ᶠ i in atTop, Center B U (H i) (I i) L A₀ (v i)) ∧
      ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ p →
        Margin B U (timeH (H i) t) (I i) (H i ^ L) := by
  obtain ⟨I,v,hf,hc⟩ := seed hs he hi
  exact ⟨I,v,hf,hc,short_iff.mp (power_window (R := regime hi.1) (I := fun x => I x.1) (z := fun x => v x.1)
    (L := L) (A₀ := A₀) hs he hw (short_time hi.1) (at_center hi.1 hf)
    ((short_fst H).eventually hc))⟩

end Corner.Isolate
