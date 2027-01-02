module
public import Resonant.Prescription.Threshold
public import Resonant.Means.Jets
public import Resonant.Pulse.Cube

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

open Physical Folds Reduce Crossing Away Isolate Locality
variable {E₁ E₂ : Base N} {u w₁ w₂ : Field N} {H₀ : ℕ → ℝ} {C : ℝ}
  {A₀ : Past N} {W : Refs N} {Y : Set (Field N)} {γ : ℝ} {I : ℕ → ℕ}

abbrev cubeData (p : Pulses N) (d : Data N) := (p.dataAt d) '' Pulse.cubeSet

lemma zero_mem (p : Pulses N) (d : Data N) : d ∈ cubeData p d := by
  refine ⟨0,Pulse.zero,?_⟩
  simp [Pulses.dataAt,Pulses.term,Data.mean]

lemma common_jets (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p) {u : Controls} (hu : Box u) :
    CommonLowerJets d (p.dataAt d u) D := by
  have hv := hf.2.2.1 u hu
  refine ⟨hne,hl,hl,fun _ _ _ => rfl,(Means.jets hd hl hr (p := (p.dataAt d u).p)
    ⟨hv.1,fun x hx => hv.2.2.2 ⟨hx.1,fun h => hx.2 ?_⟩⟩).2⟩
  obtain ⟨y,hy,t,ht,rfl⟩ := h
  exact ⟨y,hy,t,Ioo_subset_Icc_self ht,rfl⟩

lemma low_monotone {e : Data N}
    (hl : LowClose d e H u w₁ c a) (hb : a ≤ b) : LowClose d e H u w₁ c b := by
  intro i hi
  obtain ⟨l,m,hl,hm,h⟩ := hl i hi
  exact ⟨l,m,hl,hm,fun he => (h he).trans hb⟩

lemma lower_order (hh : Down H₀) (L C : ℝ) (ha : 0 < a) :
    ∀ᶠ i in atTop, C*(H₀ i)^(L+1) ≤ (H₀ i)^L / a := by
  have h : Tendsto (fun i => C * H₀ i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  filter_upwards [h.eventually (Iic_mem_nhds (one_div_pos.mpr ha))] with i hi
  rw [Real.rpow_add_one (hh.1 i).ne',mul_left_comm]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (hh.1 i).le L)

lemma uniform_compare (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p) (hh : Down p.H) (hL : 0 < p.L)
    (hw : UniformLocalSpectrum (cubeData p d) W W) :
    ∃ c > 0, ∀ᶠ i in atTop, ∀ u, Box u →
      let h := p.H i
      let e := p.dataAt d u
      LowClose d e h (W d D h) (W e D h) c (h^p.L/8) := by
  obtain ⟨c,hc,_,_,_,_,hg⟩ := hw
  have hz : Flat (fun _ => 0) := by
    intro K _
    exact ⟨1,one_pos,(show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun h hh => by
      simp [Real.rpow_nonneg (show (0:ℝ) < h from hh).le]⟩
  obtain ⟨C,hC,h⟩ := hg _ hz 1 one_pos 0 (p.L+1) (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [(down hh).eventually h,lower_order hh p.L C (by norm_num : (0:ℝ) < 8)]
    with i hi he u hu
  exact low_monotone (hi _ (zero_mem p d) _ ⟨u,hu,rfl⟩ D (common_jets hd hl hne hr hf hu)
    _ _ (.inl (fun _ _ => rfl)) (.inl (fun _ _ => rfl))).1 he


lemma uniform_adjusted (hh : Down p.H) (hL : 0 < p.L)
    (hV : ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop,
      ∀ h ∈ Icc (p.H i/2) (2*p.H i), SquareJet d (fun u x => logD l
        (fun t => adjusted p d A₀ i u t x - W (p.dataAt d u) D t x) h) k (C*(p.H i)^K)) :
    ∀ᶠ i in atTop, ∀ u, Box u →
      let h := p.H i
      SupLE d (adjusted p d A₀ i u h - W (p.dataAt d u) D h) (h * (h^p.L/16)) := by
  obtain ⟨C,hC,h⟩ := hV 0 0 ((p.L+1)+1) (by positivity)
  filter_upwards [h,lower_order hh (p.L+1) C (by norm_num : (0:ℝ) < 16)]
    with i hi he u hu
  dsimp only
  intro x hx
  have hh' := hh.1 i
  have h' := (hi (p.H i) ⟨by linarith,by linarith⟩ u hu).2.1 x hx
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,logD,iteratedDeriv_zero,Real.exp_zero,
    mul_one] at h'
  rw [Real.rpow_add_one hh'.ne' p.L,mul_comm ((p.H i)^p.L),mul_div_assoc] at he
  exact h'.trans he

end Corner.Prescription
