import OMAReductions.R_mo_337937_R1
import Mathlib

/-!
Proof of `mo-337937.R1.H2`: compatible block actions on a tensor-square splitting
uniquely extend to group homomorphisms on the generated subgroup, preserving
all intertwiners.
-/

open scoped TensorProduct
open OMA.S_mo_337937

private lemma congr_one {n : ℕ} (t : TensorSquare n) :
    TensorProduct.congr (1 : Coordinates n ≃ₗ[ℝ] Coordinates n) 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add _ _ hx hy => rw [map_add, hx, hy]
  | tmul x y => rfl

private lemma congr_mul {n : ℕ} (g₁ g₂ : Coordinates n ≃ₗ[ℝ] Coordinates n) (t : TensorSquare n) :
    TensorProduct.congr (g₁ * g₂) (g₁ * g₂) t =
      TensorProduct.congr g₁ g₁ (TensorProduct.congr g₂ g₂ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => simp [map_add, hx, hy]
  | tmul x y => rfl

private lemma compatible_unique {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d)
    (g : Coordinates n ≃ₗ[ℝ] Coordinates n)
    (q₁ q₂ : (j : Fin 4) → Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j))
    (h₁ : Compatible e (g, q₁)) (h₂ : Compatible e (g, q₂)) :
    ∀ j, q₁ j = q₂ j := by
  intro j
  apply LinearEquiv.ext
  intro y
  obtain ⟨t, rfl⟩ := OMA.R_mo_337937_R1.block_surj e j y
  exact (h₁.2 t j).symm.trans (h₂.2 t j)

private lemma compatible_one {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d) :
    Compatible e ((1 : Coordinates n ≃ₗ[ℝ] Coordinates n), fun _ => 1) := by
  refine ⟨rfl, fun t j => ?_⟩
  rw [congr_one]
  rfl

private lemma compatible_mul {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d)
    {g₁ g₂ : Coordinates n ≃ₗ[ℝ] Coordinates n}
    {q₁ q₂ : (j : Fin 4) → Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j)}
    (h₁ : Compatible e (g₁, q₁)) (h₂ : Compatible e (g₂, q₂)) :
    Compatible e (g₁ * g₂, fun j => q₁ j * q₂ j) := by
  have h10 : q₁ 0 = 1 := h₁.1
  have h20 : q₂ 0 = 1 := h₂.1
  refine ⟨?_, fun t j => ?_⟩
  · change q₁ 0 * q₂ 0 = 1
    rw [h10, h20, mul_one]
  · change e (TensorProduct.congr (g₁ * g₂) (g₁ * g₂) t) j = (q₁ j * q₂ j) (e t j)
    rw [congr_mul, h₁.2, h₂.2]
    rfl

private lemma compatible_inv {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d)
    {g : Coordinates n ≃ₗ[ℝ] Coordinates n}
    {q : (j : Fin 4) → Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j)}
    (h : Compatible e (g, q)) :
    Compatible e (g⁻¹, fun j => (q j)⁻¹) := by
  have h0 : q 0 = 1 := h.1
  refine ⟨?_, fun t j => ?_⟩
  · change (q 0)⁻¹ = 1
    rw [h0, inv_one]
  · change e (TensorProduct.congr g⁻¹ g⁻¹ t) j = (q j)⁻¹ (e t j)
    have hmul : TensorProduct.congr g g (TensorProduct.congr g⁻¹ g⁻¹ t) = t := by
      rw [← congr_mul, mul_inv_cancel, congr_one]
    have heq : e t j = q j (e (TensorProduct.congr g⁻¹ g⁻¹ t) j) := by
      simpa [hmul] using h.2 (TensorProduct.congr g⁻¹ g⁻¹ t) j
    have happ := congrArg (q j).symm heq
    simpa using happ.symm

private def compatSubgroup {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d) :
    Subgroup (Coordinates n ≃ₗ[ℝ] Coordinates n) where
  carrier := {g | ∃ q : (j : Fin 4) → Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j), Compatible e (g, q)}
  one_mem' := ⟨fun _ => 1, compatible_one e⟩
  mul_mem' := by
    rintro _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    exact ⟨fun j => q₁ j * q₂ j, compatible_mul e h₁ h₂⟩
  inv_mem' := by
    rintro _ ⟨q, h⟩
    exact ⟨fun j => (q j)⁻¹, compatible_inv e h⟩

private lemma extend_from_subgroup {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d)
    (K : Subgroup (Coordinates n ≃ₗ[ℝ] Coordinates n))
    (hle : K ≤ compatSubgroup e) :
    ∃ σ : (j : Fin 4) → K →* Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j),
      ∀ g : K, Compatible e (g.val, fun j => σ j g) := by
  classical
  have hex : ∀ g : K, ∃ q : (j : Fin 4) → Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j),
      Compatible e (g.val, q) := fun g => hle g.2
  choose q hq using hex
  refine ⟨fun j =>
    { toFun := fun g => q g j
      map_one' := compatible_unique e 1 (q 1) (fun _ => 1) (hq 1) (compatible_one e) j
      map_mul' := fun g₁ g₂ =>
        compatible_unique e (g₁.val * g₂.val) (q (g₁ * g₂)) (fun j => q g₁ j * q g₂ j)
          (hq (g₁ * g₂)) (compatible_mul e (hq g₁) (hq g₂)) j }, hq⟩

private def intertwinerSubgroup {n : ℕ} {d : Fin 4 → ℕ}
    {K : Subgroup (Coordinates n ≃ₗ[ℝ] Coordinates n)}
    (σ₁ : K →* Coordinates (d 1) ≃ₗ[ℝ] Coordinates (d 1))
    (u : Coordinates n ≃ₗ[ℝ] Coordinates (d 1)) : Subgroup K where
  carrier := {g | ∀ v, u (g.val v) = σ₁ g (u v)}
  one_mem' := fun v => by
    rw [map_one]
    rfl
  mul_mem' := by
    intro a b ha hb v
    rw [map_mul]
    change u (a.val (b.val v)) = σ₁ a (σ₁ b (u v))
    rw [← hb v, ← ha (b.val v)]
  inv_mem' := by
    intro a ha v
    rw [map_inv]
    have h1 : u v = σ₁ a (u (a⁻¹.val v)) := by
      have := ha (a⁻¹.val v)
      have haa : a.val (a⁻¹.val v) = v := by
        change (a.val * a.val⁻¹) v = v
        rw [mul_inv_cancel]; rfl
      rw [haa] at this
      exact this
    have h2 := congrArg (σ₁ a).symm h1
    simpa using h2.symm

theorem OMA.solution : OMA.R_mo_337937_R1.H2 := by
  intro n d ι e p hp
  dsimp only
  have hle : Subgroup.closure (Set.range fun i => (p i).1) ≤ compatSubgroup e := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(p i).2, hp i⟩
  obtain ⟨σ, hcompat⟩ := extend_from_subgroup e _ hle
  have hgen : ∀ (i : ι) (g : Subgroup.closure (Set.range fun i => (p i).1)),
      g.val = (p i).1 → ∀ j, σ j g = (p i).2 j := by
    rintro i ⟨gv, hgv⟩ hg j
    dsimp only at hg
    have hpi : Compatible e (gv, (p i).2) := by
      cases hg
      exact hp i
    exact compatible_unique e gv (fun j => σ j ⟨gv, hgv⟩) (p i).2 (hcompat ⟨gv, hgv⟩) hpi j
  refine ⟨σ, hcompat, hgen, ?_⟩
  intro u hu g
  let H := intertwinerSubgroup (σ 1) u
  have hH : H = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmem : x ∈ (H.map (Subgroup.subtype _)) := by
      have hsub : Subgroup.closure (Set.range fun i => (p i).1) ≤ H.map (Subgroup.subtype _) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨(p i).1, Subgroup.subset_closure ⟨i, rfl⟩⟩, ?_, rfl⟩
        intro v
        rw [hgen i ⟨(p i).1, Subgroup.subset_closure ⟨i, rfl⟩⟩ rfl 1]
        exact hu i v
      exact hsub hx
    rcases hmem with ⟨⟨y, hy⟩, hyH, hyx⟩
    subst hyx
    exact hyH
  have hgH : g ∈ H := by rw [hH]; trivial
  exact hgH
