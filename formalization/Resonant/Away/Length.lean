module
public import Corner.Actual

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {S T : Set ℝ} {H p : ℝ}


def LengthBound (S : Set ℝ) (p : ℝ) :=
  ∃ C > 0, ∀ᶠ H in 𝓝[>] (0:ℝ), outsideLength S H ≤ C * H ^ p

lemma finite_interval (S : Set ℝ) (H : ℝ) : volume (Ioo 0 H \ S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)

lemma length_le (S : Set ℝ) (hp : 0 < H) : outsideLength S H ≤ H := by
  unfold outsideLength
  exact (measureReal_mono sdiff_subset (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).trans_eq
    ((Real.volume_real_Ioo_of_le hp.le).trans (sub_zero _))

lemma length_half (S : Set ℝ) (H : ℝ) :
    outsideLength S H ≤ outsideLength S (H/2) + volume.real (Icc (H/2) (2*(H/2)) \ S) := by
  have he : Ioo 0 H \ S ⊆ (Ioo 0 (H/2) \ S) ∪ (Icc (H/2) (2*(H/2)) \ S) := by
    rintro t ⟨⟨hp,ht⟩,hs⟩
    rcases lt_or_ge t (H/2) with hl|hl
    · exact Or.inl ⟨⟨hp,hl⟩,hs⟩
    exact Or.inr ⟨⟨hl,by linarith⟩,hs⟩
  have hf : volume ((Ioo 0 (H/2) \ S) ∪ (Icc (H/2) (2*(H/2)) \ S)) ≠ ⊤ :=
    measure_union_ne_top (finite_interval S (H/2)) (ne_top_of_le_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top : volume (Icc (H/2) (2*(H/2))) ≠ ⊤) (measure_mono sdiff_subset))
  exact (measureReal_mono he hf).trans (measureReal_union_le ..)

/-- Sum the dyadic estimates by retaining the length of the last interval.
No measurability of the exceptional parameter set is needed. -/
lemma from_windows (hp : 0 < p) (hc : 0 < C)
    (hb : ∀ᶠ H in 𝓝[>] (0:ℝ), volume.real (Icc H (2*H) \ S) ≤ C * H ^ p) :
    LengthBound S p := by
  obtain ⟨r,hr,he⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hb
  let q := (1/2:ℝ) ^ p
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  let M := C / (1-q)
  have hm : 0 < M := div_pos hc (sub_pos.mpr hq)
  have hi (n : ℕ) (H : ℝ) (hH : H ∈ Ioo 0 r) :
      outsideLength S H ≤ M * H ^ p + H * (1/2:ℝ)^n := by
    obtain ⟨hH,hlt⟩ := hH
    induction n generalizing H with
    | zero =>
      rw [pow_zero,mul_one]
      exact (length_le S hH).trans
        (le_add_of_nonneg_left (show 0 ≤ M * H ^ p by positivity))
    | succ n ih =>
      have hh : H/2 ∈ Ioo 0 r := ⟨by positivity,by linarith⟩
      have ht : C * (H/2) ^ p ≤ C * H ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hc.le
      refine (length_half S H).trans ((add_le_add (ih _ hh.1 hh.2) ((he hh).trans ht)).trans ?_)
      have hM : M*(1-q) = C := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
      rw [div_eq_mul_one_div H 2,Real.mul_rpow hH.le (by norm_num),pow_succ]
      dsimp only [q] at hM
      exact le_of_eq (by rw [← hM]; ring)
  refine ⟨M,hm,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with H hH
  have hd : Tendsto (fun n : ℕ => M*H^p + H*(1/2:ℝ)^n) atTop (𝓝 (M*H^p)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul H |>.const_add (M*H^p)
  exact ge_of_tendsto hd (Eventually.of_forall fun n => hi n H hH)


lemma length_eventually (he : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → h ∈ T) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), outsideLength T H ≤ outsideLength S H := by
  obtain ⟨r,hr,hb⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hr] with H hH
  exact measureReal_mono (fun x hx => ⟨hx.1,fun hs => hx.2 (hb
    (show x ∈ Ioo 0 r from ⟨hx.1.1,hx.1.2.trans hH.2⟩) hs)⟩) (finite_interval S H)

lemma LengthBound.mono (hb : LengthBound S p) (he : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → h ∈ T) :
    LengthBound T p := by
  obtain ⟨C,hc,hb⟩ := hb
  exact ⟨C,hc,((length_eventually he).and hb).mono fun _ hi => hi.1.trans hi.2⟩

lemma LengthBound.univ (p : ℝ) : LengthBound Set.univ p := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with H hp
  change 0 < H at hp
  simp only [outsideLength,sdiff_univ,measureReal_empty]
  positivity

lemma LengthBound.inter (hs : LengthBound S p) (ht : LengthBound T p) :
    LengthBound (S ∩ T) p := by
  obtain ⟨A,ha,ha'⟩ := hs
  obtain ⟨B,hb,hb'⟩ := ht
  refine ⟨A+B,add_pos ha hb,?_⟩
  filter_upwards [ha',hb'] with H h₁ h₂
  rw [add_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold outsideLength
  rw [show Ioo 0 H \ (S ∩ T) = (Ioo 0 H \ S) ∪ (Ioo 0 H \ T) by
    ext
    simp only [Set.mem_sdiff,mem_inter_iff,mem_union]
    tauto]
  exact measureReal_union_le ..

lemma LengthBound.all {ι : Type} [Finite ι] {G : ι → Set ℝ}
    (hb : ∀ i, LengthBound (G i) p) : LengthBound (⋂ i, G i) p := by
  have h (s : Finset ι) : LengthBound (⋂ i ∈ s, G i) p := by
    induction s using Finset.induction_on with
    | empty => simpa using LengthBound.univ p
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hb i).inter ih
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

lemma flat_of_lengths (hb : ∀ K : ℝ, 0 < K → ∃ p ≥ K, LengthBound S p) :
    Flat (outsideLength S) := by
  intro K hK
  obtain ⟨p,hp,C,hc,hb⟩ := hb K hK
  refine ⟨C,hc,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT one_pos] with H he hh
  have hn : 0 ≤ outsideLength S H := measureReal_nonneg
  rw [abs_of_nonneg hn]
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le hp) hc.le)

end Corner.Away
