import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

structure FinGroup (α : Type*) where
    finite : Fintype α
    mul : α → α → α
    one : α
    inv : α → α
    mul_assoc : ∀ (a b c : α), mul (mul a b) c = mul a (mul b c)
    mul_one : ∀ (a : α), mul a one = a
    one_mul : ∀ (a : α), mul one a = a
    mul_inv : ∀ (a : α), mul a (inv a) = one
    inv_mul : ∀ (a : α), mul (inv a) a = one

namespace FinGroup

theorem inv_one (G : FinGroup α) : G.inv G.one = G.one := by
    have h : G.mul (G.inv G.one) G.one = G.one := by
        apply G.inv_mul G.one
    rw [G.mul_one] at h
    exact h

theorem inv_unique_left (G : FinGroup α) : ∀ (a b : α), G.mul a b = G.one →  b = G.inv a := by
    intro a b h
    rw [← G.mul_inv a] at h
    have h2 : G.mul (G.inv a) (G.mul a b) =
        G.mul (G.inv a) (G.mul a (G.inv a)) := by
        rw [h]
    simp [← G.mul_assoc, G.inv_mul, G.one_mul] at h2
    exact h2

theorem inv_unique_right (G : FinGroup α) : ∀ (a b : α), G.mul a b = G.one →  a = G.inv b  := by
    intro a b h
    rw [← G.mul_inv a] at h
    have h2 : G.mul (G.mul a b) (G.inv b) =
        G.mul (G.mul a (G.inv a)) (G.inv b) := by
        rw [h]
    simp [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
    exact h2

theorem inv_inv (G : FinGroup α) : ∀ (a : α), G.inv (G.inv a) = a := by
    intro a
    apply Eq.symm
    apply inv_unique_left G (G.inv a)
    rw [G.inv_mul]

theorem inv_prod (G : FinGroup α) : ∀ (a b : α), G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
    intro a b
    apply Eq.symm
    apply inv_unique_right G (G.mul (G.inv b) (G.inv a)) (G.mul a b)
    simp [G.mul_assoc]
    simp [← G.mul_assoc, G.inv_mul, G.mul_one]

-- Align univ with standard Finset.univ using the Fintype instance from G
def univ (G : FinGroup α) : Finset α :=
  haveI := G.finite
  Finset.univ

def order (G : FinGroup α) := Finset.card (univ G)
end FinGroup

structure FinGroupHom (G : FinGroup α) (H : FinGroup β) where
    map : α → β
    is_hom : ∀ (a : α) (b : α), map (G.mul a b) = H.mul (map a) (map b)

structure SubGroup (G : FinGroup α) where
    S : Finset α
    subset : S ⊆ G.univ
    one_member : G.one ∈ S
    mul_closed : ∀ (x y : α), x ∈ S → y ∈ S → G.mul x y ∈ S
    inv_closed : ∀ (x : α), x ∈ S → G.inv x ∈ S

namespace SubGroup
def order {G : FinGroup α} (H : SubGroup G) := H.S.card
end SubGroup
