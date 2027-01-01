module
public import Resonant.Reference.Preliminary

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}

def slopeModel (q : Field N) (σ : ℝ) := fun x t => q x * (σ*t)

def deficit (Y : E N → Line) (q : Field N) (σ : ℝ) := Y - slopeModel q σ

lemma deficit_symbol (ho : IsOpen O) (hq : Smooth O q) (he : LinearEnds O q Y)
    (hσ : Side σ) (m : ℤ) : NormalODE.Symbol O σ m (deficit Y q σ) := by
  have hy : Reg O Y := by
    have hg : Reg O (model q σ) :=
      ((cap_symbol O hσ 1).by_coeff hq ho).reg
    simpa only [sub_add_cancel] using (he σ hσ m).reg.add hg
  apply (he _ hσ m).agree ho hσ
  · exact hy.sub (fun x hx t => ((hq x hx).comp (f := Prod.fst) (x,t) contDiffAt_fst).mul
      (contDiffAt_const.mul contDiffAt_snd))
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht x _
  simp only [deficit,slopeModel,model,Pi.sub_apply,Pi.mul_apply,coeff,cap,hσ.twice,
    step_high 1 ht,zpow_one]

lemma side_abs (hσ : Side σ) (ht : 0 ≤ σ*t) : |t| = σ*t := by
  rw [← abs_of_nonneg ht,abs_mul,hσ.abs,one_mul]

lemma Tube.deficit (hw : Tube v d D T W) (hd : Geometry d) (hσ : Side σ) (m : ℤ) :
    NormalODE.Symbol (region T) σ m (RefBuild.deficit (W 0) (ratio T) σ) :=
  deficit_symbol (region_open T) (ratio_pos hd T).1 (Inner.tails hw) hσ _

def sideMean (d : Data N) (T : Collar d) (σ : ℝ) (x : E N) :=
  d.p x + ratio T x * (σ*T.ρ x)

lemma side_mean_eq (hd : Geometry d) (hx : x ∈ region T) (hσ : Side σ)
    (hs : 0 ≤ σ*T.ρ x) : sideMean d T σ x = d.m x := by
  rw [sideMean,Data.m,ratio_mul hd hx,abs_mul,abs_of_pos ((ratio_pos hd T).2 _ hx),side_abs hσ hs]

lemma Tube.first (hw : Tube v d D T W) (hd : Geometry d) (hk : K ⊆ band d) (hc : IsCompact K)
    (hσ : Side σ) (hs : ∀ x ∈ K, 0 ≤ σ*T.ρ x) :
    Est K 1 1 (inside d T.ρ W 0 - fixed (sideMean d T σ)) := by
  have he := scan_nat (i := 0) (region_open T) (hk.trans (band_region T)) hc (coord_smooth T)
    zero_lt_one hσ hs (hw.deficit hd hσ 0)
  apply ((id_est K 1).times he (c := 1) (by simp)).congr
  refine near_on (subset_univ _) isOpen_univ fun t ht x _ => ?_
  simp [inside,innerSum,trunc,value,scan,sample,RefBuild.deficit,slopeModel,fixed,
    sideMean]
  field_simp

lemma Preliminary.half (hf : Preliminary d T W f) (hw : Tube v d D T W) (hd : Geometry d)
    (hk : K ⊆ band d) (hc : IsCompact K) (hσ : Side σ)
    (hs : ∀ x ∈ K, 0 ≤ σ*T.ρ x) (i : ℕ) :
    Size K 1 (logs i (f - fixed d.m)) := by
  have h1 := ((hf.inner 0).restrict hk).lower (b := 1) (by norm_num)
  have h2 := (hw.first hd hk hc hσ hs).loss (show 1 ≤ expo by norm_num [expo])
  have h := h1.add h2
  rw [sub_add_sub_cancel] at h
  obtain ⟨C,hC,hu⟩ := (h.logs i).size
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with t ht x hx
  have he := side_mean_eq hd (band_region T (hk hx)) hσ (hs _ hx)
  simpa only [logs,Pi.sub_apply,fixed,he] using ht _ hx

lemma Preliminary.mean (hf : Preliminary d T W f) (hw : Tube v d D T W) (hd : Geometry d)
    (i : ℕ) : Size d.closed 1 (logs i (f - fixed d.m)) := by
  have hc := band_compact hd
  have ht : ContinuousOn T.ρ (band d) := fun _ hx =>
    (coord_smooth T _ (band_region T hx)).continuousAt.continuousWithinAt
  have hl : IsCompact {x ∈ band d | T.ρ x ≤ 0} :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le ht continuousOn_const) fun _ hx => hx.1
  have hu : IsCompact {x ∈ band d | 0 ≤ T.ρ x} :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_const ht) fun _ hx => hx.1
  have h1 := hf.half hw hd (K := {x ∈ band d | T.ρ x ≤ 0}) (fun _ hx => hx.1) hl
    (Or.inl rfl) (fun _ hx => by simpa using hx.2) i
  have h2 := hf.half hw hd (K := {x ∈ band d | 0 ≤ T.ρ x}) (fun _ hx => hx.1) hu
    (Or.inr rfl) (fun _ hx => by simpa using hx.2) i
  refine ((h1.join h2).join (hf.outer.logs i).size).restrict fun x hx => ?_
  by_cases he : x ∈ d.strip
  · have h : x ∈ band d := ⟨hx,(strip_dist hd he).le⟩
    exact Or.inl ((le_total (T.ρ x) 0).imp (fun hv => ⟨h,hv⟩) (fun hv => ⟨h,hv⟩))
  exact Or.inr ⟨hx,he⟩

end Corner.RefBuild
