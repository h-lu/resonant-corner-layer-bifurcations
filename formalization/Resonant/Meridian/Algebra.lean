module
public import Resonant.Meridian.Parts

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}


def Bounds (f : Wave) (j : ℕ) :=
  ∀ i : ℕ, ∃ C > 0, ∀ z x : ℝ,
    (1+|z|)^j * ‖iteratedFDeriv ℝ i (Function.uncurry f) (z,x)‖ ≤ C

lemma bounds (hf : rapidWave f) (j : ℕ) : Bounds f j := fun i => hf.2.2 i j

lemma Bounds.map (hf : Bounds f j) (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (L : ℂ →L[ℝ] ℂ) : Bounds (fun z x => L (f z x)) j := by
  intro i
  obtain ⟨C,hC,hb⟩ := hf i
  refine ⟨(‖L‖+1)*C,by positivity,fun z x => ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (L.norm_iteratedFDeriv_comp_left (x := (z,x)) (n := i) hs.contDiffAt (by simp))
    (show 0 ≤ (1+|z|)^j by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by linarith) (hb z x) (by positivity) (by positivity)

lemma map_rapid (hf : rapidWave f) (L : ℂ →L[ℝ] ℂ) :
    rapidWave (fun z x => L (f z x)) :=
  ⟨L.contDiff.comp hf.1,fun z x => congrArg L (hf.2.1 z x),
    fun i j => (bounds hf j).map hf.1 L i⟩

lemma smul_rapid (hf : rapidWave f) (s : ℂ) : rapidWave (s • f) :=
  map_rapid hf ((ContinuousLinearMap.mul ℝ ℂ) s)

lemma star_rapid (hf : rapidWave f) : rapidWave (star f) :=
  map_rapid hf Complex.conjCLE.toContinuousLinearMap

lemma add_rapid (hf : rapidWave f) (hg : rapidWave g) : rapidWave (f + g) := by
  refine ⟨hf.1.add hg.1,fun z => (hf.2.1 z).add (hg.2.1 z),fun i j => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2.2 i j
  obtain ⟨D,hD,hd⟩ := hg.2.2 i j
  refine ⟨C+D,by positivity,fun z x => ?_⟩
  change _ * ‖iteratedFDeriv ℝ i (Function.uncurry f + Function.uncurry g) (z,x)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.of_le (by simp)).contDiffAt (hg.1.of_le (by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hb z x) (hd z x)

lemma sub_rapid (hf : rapidWave f) (hg : rapidWave g) : rapidWave (f - g) := by
  simpa [sub_eq_add_neg] using add_rapid hf (smul_rapid hg (-1))

lemma zero_rapid : rapidWave 0 := by
  refine ⟨contDiff_const,fun _ _ => rfl,fun i j => ⟨1,one_pos,fun z x => ?_⟩⟩
  change _ * ‖iteratedFDeriv ℝ i (0 : ℝ × ℝ → ℂ) (z,x)‖ ≤ _
  simp

lemma sum_rapid {ι : Type*} (A : Finset ι) {u : ι → Wave} (hu : ∀ i ∈ A, rapidWave (u i)) :
    rapidWave (∑ i ∈ A, u i) := by
  induction A using Finset.induction_on with
  | empty => simpa using zero_rapid
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact add_rapid (hu _ (Finset.mem_insert_self _ _))
      (ih fun k hk => hu _ (Finset.mem_insert_of_mem hk))



lemma Bounds.mul (hf : Bounds f j) (hg : Bounds g 0)
    (hs : ContDiff ℝ ∞ (Function.uncurry f)) (ht : ContDiff ℝ ∞ (Function.uncurry g)) :
    Bounds (f*g) j := by
  intro n
  choose C hc hC using hf
  choose D hd hD using hg
  let B (i : ℕ) := (n.choose i : ℝ)*C i*D (n-i)
  have hn (i : ℕ) : 0 ≤ B i := by
    unfold B
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _).le) (hd _).le
  refine ⟨(∑ i ∈ Finset.range (n+1), B i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => hn i) one_pos,fun z x => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hs ht (z,x) (n := n) (by simp))
    (show 0 ≤ (1+|z|)^j by positivity)) ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right zero_le_one)
  rw [← mul_assoc,mul_left_comm]
  have hd' := hD (n-i) z x
  rw [pow_zero,one_mul] at hd'
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC i z x) (by positivity))
    hd' (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hc _).le)

lemma mul_rapid (hf : rapidWave f) (hg : rapidWave g) : rapidWave (f*g) :=
  ⟨hf.1.mul hg.1,fun z => (hf.2.1 z).mul (hg.2.1 z),
    fun i j => (bounds hf j).mul (bounds hg 0) hf.1 hg.1 i⟩


end Corner.Meridian
